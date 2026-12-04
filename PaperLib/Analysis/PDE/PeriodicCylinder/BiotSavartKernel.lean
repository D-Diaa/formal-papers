/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Periodized 3D Biot–Savart Kernel and Newtonian Hessian on $\mathbb{R}^2 \times \mathbb{T}$

This module develops the $2\pi$-periodized three-dimensional Biot–Savart kernel, its spatial
gradient kernel, and the $2\pi$-periodized Newtonian potential Hessian on the cylinder
$\mathbb{R}^2 \times \mathbb{T}$ ($\mathbb{T} = \mathbb{R} / 2\pi\mathbb{Z}$), together with sharp
near-field, far-field, and far-field difference decay bounds.

Note on vertical-axis singularities in far-field bounds: along the vertical axis $\{y = 0\}$,
the point $(y, z) = (0, \pi / 2)$ satisfies $\sqrt{\|y\|^2 + z^2} = \pi / 2 \ge 1$ and
$|z| \le \pi$ while $\|y\| = 0$ and $K(0, \pi / 2)_2 > 0$. Consequently, the unguarded horizontal
far-field estimates $\|K(y, z)\| \le C \|y\|^{-1}$ and $|N_{i,j}(y, z)| \le C \|y\|^{-2}$ require
$y \neq 0$, whereas the global bounds $3 (\|y\| + 1)^{-1}$ and $10 (\|y\| + 1)^{-2}$ hold
uniformly for all $|z| \le \pi$ with $1 \le \sqrt{\|y\|^2 + z^2}$.

## Main declarations

* `PeriodicCylinder.biotSavart3DTerm`, `PeriodicCylinder.cyl3BiotSavartKernel`,
  `PeriodicCylinder.summable_biotSavart3DTerm`, `PeriodicCylinder.cyl3BiotSavartKernel_periodic`,
  `PeriodicCylinder.cyl3BiotSavartKernel_neg`:
  3D Biot–Savart summand, $2\pi$-periodized series, $O(k^{-2})$ summability, periodicity, oddness.
* `PeriodicCylinder.norm_cyl3BiotSavartKernel_le_inv_add_inv`,
  `PeriodicCylinder.exists_norm_cyl3BiotSavartKernel_le`,
  `PeriodicCylinder.norm_cyl3BiotSavartKernel_le_nearField`,
  `PeriodicCylinder.norm_cyl3BiotSavartKernel_le_div_nearField`,
  `PeriodicCylinder.norm_cyl3BiotSavartKernel_le_div_farField`,
  `PeriodicCylinder.norm_cyl3BiotSavartKernel_le_inv_sqrt_farField`,
  `PeriodicCylinder.norm_cyl3BiotSavartKernel_le_inv_norm_farField`:
  fundamental-domain bound and sharp near-field / far-field decay regimes.
* `PeriodicCylinder.newtonHessian3DTerm`, `PeriodicCylinder.cyl3NewtonHessian`,
  `PeriodicCylinder.cyl3BiotSavartGradKernel`, `PeriodicCylinder.summable_newtonHessian3DTerm`,
  `PeriodicCylinder.cyl3NewtonHessian_periodic`,
  `PeriodicCylinder.abs_cyl3NewtonHessian_le_nearField`,
  `PeriodicCylinder.abs_cyl3NewtonHessian_le_farField`,
  `PeriodicCylinder.abs_cyl3NewtonHessian_sub_le`,
  `PeriodicCylinder.exists_abs_cyl3NewtonHessian_sub_le`:
  $2\pi$-periodized Newtonian Hessian, Biot–Savart gradient kernel, and $O(\|x_0 - y\|^{-3})$
  far-field difference decay.
* `PeriodicCylinder.cyl3BiotSavartKernel_zero_pi_div_two_apply_two_pos`,
  `PeriodicCylinder.cyl3BiotSavartKernel_zero_pi_div_two_ne_zero`,
  `PeriodicCylinder.not_exists_farField_inv_norm_at_zero`,
  `PeriodicCylinder.cyl3BiotSavartKernel_single_zero_ne_zero`,
  `PeriodicCylinder.cyl3NewtonHessian_single_zero_neg`,
  `PeriodicCylinder.cyl3NewtonHessian_sub_ne_zero_witness`:
  vertical-axis sharpness witness and positive / negative nontriviality witnesses.
-/

@[expose] public section

noncomputable section

namespace PeriodicCylinder

open Filter Set
open scoped Topology

/-! ### Section 1: Euclidean 3D Lift and Telescoping Series Helpers -/

section Helpers

private lemma norm_sq_toLp_fin3 (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [add_assoc]

private lemma norm_sq_cyl_vec (y : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    ‖(WithLp.toLp 2 ![y 0, y 1, w] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖y‖ ^ 2 + w ^ 2 := by
  rw [norm_sq_toLp_fin3, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, add_assoc]

private lemma norm_cyl_vec (y : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    ‖(WithLp.toLp 2 ![y 0, y 1, w] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (‖y‖ ^ 2 + w ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_cyl_vec]

private lemma abs_coord_le_norm_fin3 (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |v i| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma abs_hessian3D_num_le (i j : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    |3 * v i * v j - (if i = j then ‖v‖ ^ 2 else 0)| ≤ 4 * ‖v‖ ^ 2 := by
  have hmul : |v i * v j| ≤ ‖v‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_coord_le_norm_fin3 v i) (abs_coord_le_norm_fin3 v j)
      (abs_nonneg _) (norm_nonneg v)
  have hite : |if i = j then ‖v‖ ^ 2 else 0| ≤ ‖v‖ ^ 2 := by split_ifs <;> simp [sq_nonneg ‖v‖]
  have hsub := abs_sub (3 * v i * v j) (if i = j then ‖v‖ ^ 2 else 0)
  have h3 : |3 * v i * v j| = 3 * |v i * v j| := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

private lemma rpow_sq_neg_three_halves {u : ℝ} (hu : 0 < u) :
    (u ^ 2) ^ (-(3 / 2 : ℝ)) = (u ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le,
    show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hu.le, Real.rpow_natCast]

private lemma rpow_neg_three_halves_le_inv_cube {A B : ℝ} (hB : 0 < B) (hBA : B ^ 2 ≤ A) :
    A ^ (-(3 / 2 : ℝ)) ≤ (B ^ 3)⁻¹ := by
  rw [Real.rpow_neg ((sq_nonneg B).trans hBA), show B ^ 3 = (B ^ 2) ^ (3 / 2 : ℝ) by
    rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB.le,
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  exact inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hB) _)
    (Real.rpow_le_rpow (sq_nonneg B) hBA (by positivity))

private lemma shift_sq_ge_pi_sq_pos {z : ℝ} (hz : |z| ≤ Real.pi) (n : ℕ) :
    Real.pi ^ 2 * (n + 1 : ℝ) ^ 2 ≤ (z + 2 * Real.pi * ((n : ℤ) + 1 : ℤ)) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi * (n + 1 : ℝ) ≤ z + 2 * Real.pi * ((n : ℤ) + 1 : ℤ) := by
    push_cast; nlinarith [(abs_le.mp hz).1, Nat.cast_nonneg (α := ℝ) n]
  nlinarith [show 0 ≤ Real.pi * (n + 1 : ℝ) by positivity]

private lemma shift_sq_ge_pi_sq_neg {z : ℝ} (hz : |z| ≤ Real.pi) (n : ℕ) :
    Real.pi ^ 2 * (n + 1 : ℝ) ^ 2 ≤ (z + 2 * Real.pi * (-((n : ℤ) + 1) : ℤ)) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : z + 2 * Real.pi * (-((n : ℤ) + 1) : ℤ) ≤ -(Real.pi * (n + 1 : ℝ)) := by
    push_cast; nlinarith [(abs_le.mp hz).2, Nat.cast_nonneg (α := ℝ) n]
  nlinarith [show 0 ≤ Real.pi * (n + 1 : ℝ) by positivity]

private lemma shift_sq_ge_pi_sq_int {s : ℝ} (hs : |s| ≤ Real.pi) (k : ℤ) :
    (1 / 16 : ℝ) * (Real.pi ^ 2 * (k : ℝ) ^ 2) ≤ (s + 2 * Real.pi * k) ^ 2 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -((n : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
    have h := shift_sq_ge_pi_sq_neg hs n
    rw [show ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 = (n + 1 : ℝ) ^ 2 by push_cast; ring]
    linarith [show 0 ≤ Real.pi ^ 2 * (n + 1 : ℝ) ^ 2 by positivity]
  · simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    positivity
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    have h := shift_sq_ge_pi_sq_pos hs n
    rw [show (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 = (n + 1 : ℝ) ^ 2 by push_cast; ring]
    linarith [show 0 ≤ Real.pi ^ 2 * (n + 1 : ℝ) ^ 2 by positivity]

private lemma z_add_two_pi_mul_ne_zero {z : ℝ} (hz_abs : |z| ≤ Real.pi) (hz : z ≠ 0) (k : ℤ) :
    z + 2 * Real.pi * k ≠ 0 := by
  intro heq
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · nlinarith [(abs_le.mp hz_abs).2, (by exact_mod_cast Int.le_sub_one_of_lt hk : (k : ℝ) ≤ -1)]
  · simp [hz] at heq
  · nlinarith [(abs_le.mp hz_abs).1, (by exact_mod_cast Int.add_one_le_of_lt hk : (1 : ℝ) ≤ k)]

private lemma pair_ne_zero_info {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hyz : (y, z) ≠ (0, 0)) :
    (y ≠ 0 ∨ z ≠ 0) ∧ 0 < ‖y‖ ^ 2 + z ^ 2 := by
  rw [ne_eq, Prod.mk.injEq, not_and_or] at hyz
  exact ⟨hyz, hyz.elim
    (fun hy ↦ add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hy)) (sq_nonneg _))
    (fun hz ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz))⟩

private lemma exists_shift_two_pi_abs_le_pi (t : ℝ) :
    ∃ m : ℤ, |t + 2 * Real.pi * (m : ℝ)| ≤ Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let q : ℝ := (t + Real.pi) / (2 * Real.pi)
  refine ⟨-⌊q⌋, ?_⟩
  rw [Int.cast_neg, show t = 2 * Real.pi * q - Real.pi by dsimp [q]; field_simp; ring, abs_le]
  constructor <;> nlinarith [Int.floor_le q, Int.lt_floor_add_one q]

private lemma abs_shift_ge_of_abs_le {z : ℝ} {k : ℤ} (hz : |z| ≤ Real.pi * |(k : ℝ)|) :
    Real.pi * |(k : ℝ)| ≤ |z + 2 * Real.pi * k| := by
  have h1 := abs_sub_abs_le_abs_sub (2 * Real.pi * (k : ℝ)) (-z)
  rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
  linarith

private lemma summable_int_of_nat_tail_le {g : ℤ → ℝ} {h : ℕ → ℝ} (z : ℝ)
    (hg_nn : ∀ k, 0 ≤ g k) (hh : Summable h)
    (hpos : ∀ n : ℕ, |z| ≤ Real.pi * ((n : ℝ) + 1) → g ((n : ℤ) + 1) ≤ h n)
    (hneg : ∀ n : ℕ, |z| ≤ Real.pi * ((n : ℝ) + 1) → g (-((n : ℤ) + 1)) ≤ h n) :
    Summable g := by
  let M : ℕ := ⌊|z| / Real.pi⌋₊ + 1
  have hzM : ∀ n : ℕ, |z| ≤ Real.pi * (((n + M : ℕ) : ℝ) + 1) := fun n ↦ by
    have hlt : |z| / Real.pi < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one (|z| / Real.pi)
    rw [div_lt_iff₀ Real.pi_pos] at hlt; push_cast
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
  have hp : Summable (fun n : ℕ ↦ g ((n : ℤ) + 1)) :=
    (summable_nat_add_iff M).mp <| Summable.of_nonneg_of_le (fun _ ↦ hg_nn _)
      (fun n ↦ hpos (n + M) (hzM n)) ((summable_nat_add_iff M).mpr hh)
  have hn : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) :=
    (summable_nat_add_iff M).mp <| Summable.of_nonneg_of_le (fun _ ↦ hg_nn _)
      (fun n ↦ hneg (n + M) (hzM n)) ((summable_nat_add_iff M).mpr hh)
  exact Summable.of_add_one_of_neg_add_one (f := g) hp hn

private lemma summable_and_tsum_le_of_floor_split {f g : ℕ → ℝ} (r : ℝ) (hr : 0 ≤ r) {B C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hC : 0 ≤ C)
    (hhead : 1 ≤ r → 0 ≤ B ∧ r * B ≤ C ∧ ∀ n, f n ≤ B)
    (htail : ∀ n, f n ≤ g n - g (n + 1)) (hgN : g ⌊r⌋₊ ≤ C) :
    Summable f ∧ (∑' n : ℕ, f n) ≤ 2 * C := by
  let N : ℕ := ⌊r⌋₊
  have hle_N : ∀ M ≤ N, ∑ n ∈ Finset.range M, f n ≤ C := fun M hMN ↦ by
    by_cases hr1 : r < 1
    · have hN0 : N = 0 := Nat.floor_eq_zero.mpr hr1
      simp [Nat.le_zero.mp (hMN.trans_eq hN0), hC]
    · obtain ⟨hB0, hrB, hfn⟩ := hhead (not_lt.mp hr1)
      exact ((Finset.sum_le_sum fun n _ ↦ hfn n).trans_eq (by simp)).trans
        ((mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hMN).trans (Nat.floor_le hr)) hB0).trans hrB)
  have hsum_M : ∀ M : ℕ, ∑ n ∈ Finset.range M, f n ≤ 2 * C := fun M ↦ by
    by_cases hMN : M ≤ N
    · linarith [hle_N M hMN]
    · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp hMN).le
      rw [Finset.sum_range_add]
      have h2 : ∑ j ∈ Finset.range K, f (N + j) ≤ C :=
        ((Finset.sum_le_sum fun j _ ↦ by simpa [add_assoc] using htail (N + j)).trans_eq
          (Finset.sum_range_sub' (fun j ↦ g (N + j)) K)).trans
          ((sub_le_self _ (hg (N + K))).trans hgN)
      linarith [hle_N N le_rfl]
  exact ⟨summable_of_sum_range_le hf hsum_M, Real.tsum_le_of_sum_range_le hf hsum_M⟩

private lemma tsum_int_le_of_zero_and_nat_bound {g : ℤ → ℝ} {h : ℕ → ℝ} {A B : ℝ}
    (hg_sum : Summable g) (hh_sum : Summable h) (hg0 : g 0 ≤ A)
    (hpos : ∀ n : ℕ, g ((n : ℤ) + 1) ≤ h n) (hneg : ∀ n : ℕ, g (-((n : ℤ) + 1)) ≤ h n)
    (hh_le : (∑' n : ℕ, h n) ≤ B) :
    (∑' k : ℤ, g k) ≤ A + 2 * B := by
  have hp_sum : Summable (fun n : ℕ ↦ g ((n : ℤ) + 1)) :=
    hg_sum.comp_injective fun _ _ hab ↦ by omega
  have hn_sum : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) :=
    hg_sum.comp_injective fun _ _ hab ↦ by omega
  have hp_le := (hp_sum.tsum_le_tsum hpos hh_sum).trans hh_le
  have hn_le := (hn_sum.tsum_le_tsum hneg hh_sum).trans hh_le
  rw [tsum_of_add_one_of_neg_add_one (f := g) hp_sum hn_sum]; linarith

private lemma tsum_inv_r_sq_add_pi_sq_le (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun n : ℕ ↦ (r ^ 2 + Real.pi ^ 2 * (n + 1 : ℝ) ^ 2)⁻¹) ∧
      (∑' n : ℕ, (r ^ 2 + Real.pi ^ 2 * (n + 1 : ℝ) ^ 2)⁻¹) ≤ 4 * (r + 1)⁻¹ := by
  have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  obtain ⟨hsum, hle⟩ := summable_and_tsum_le_of_floor_split r hr
    (f := fun n ↦ (r ^ 2 + Real.pi ^ 2 * (n + 1 : ℝ) ^ 2)⁻¹)
    (g := fun n ↦ (1 + (n : ℝ))⁻¹) (B := (r ^ 2)⁻¹) (C := 2 * (r + 1)⁻¹)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by positivity)
    (fun hr1 ↦ ⟨by positivity, by
      rw [show r * (r ^ 2)⁻¹ = 1 / r by field_simp, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith,
      fun n ↦ inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (Real.pi * (n + 1 : ℝ))])⟩)
    (fun n ↦ by
      rw [show (1 + (n : ℝ))⁻¹ - (1 + ((n + 1 : ℕ) : ℝ))⁻¹ =
          ((1 + (n : ℝ)) * (1 + ((n + 1 : ℕ) : ℝ)))⁻¹ by
        have : 0 < 1 + (n : ℝ) := by positivity
        have : 0 < 1 + ((n + 1 : ℕ) : ℝ) := by positivity
        field_simp; push_cast; ring]
      have hmul := mul_le_mul_of_nonneg_right hpi2 (sq_nonneg (n + 1 : ℝ))
      exact inv_anti₀ (by positivity)
        (by push_cast; nlinarith [sq_nonneg r, Nat.cast_nonneg (α := ℝ) n]))
    (by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [Nat.lt_floor_add_one r, Nat.cast_nonneg (α := ℝ) ⌊r⌋₊])
  exact ⟨hsum, by linarith⟩

private lemma tsum_rpow_neg_three_halves_le (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun n : ℕ ↦ (r ^ 2 + Real.pi ^ 2 * (n + 1 : ℝ) ^ 2) ^ (-(3 / 2 : ℝ))) ∧
      (∑' n : ℕ, (r ^ 2 + Real.pi ^ 2 * (n + 1 : ℝ) ^ 2) ^ (-(3 / 2 : ℝ))) ≤
        8 * ((r + 1) ^ 2)⁻¹ := by
  have hpi3 : 27 ≤ Real.pi ^ 3 := by
    have h3 : (3 : ℝ) ^ 3 < Real.pi ^ 3 :=
      pow_lt_pow_left₀ Real.pi_gt_three (by norm_num) (by decide)
    norm_num at h3; exact h3.le
  obtain ⟨hsum, hle⟩ := summable_and_tsum_le_of_floor_split r hr
    (f := fun n ↦ (r ^ 2 + Real.pi ^ 2 * (n + 1 : ℝ) ^ 2) ^ (-(3 / 2 : ℝ)))
    (g := fun n ↦ ((1 + (n : ℝ)) ^ 2)⁻¹) (B := (r ^ 3)⁻¹) (C := 4 * ((r + 1) ^ 2)⁻¹)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by positivity)
    (fun hr1 ↦ ⟨by positivity, by
      rw [show r * (r ^ 3)⁻¹ = 1 / r ^ 2 by field_simp, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith,
      fun n ↦ rpow_neg_three_halves_le_inv_cube (by positivity)
        (by nlinarith [sq_nonneg (Real.pi * (n + 1 : ℝ))])⟩)
    (fun m ↦ by
      set a : ℝ := 1 + (m : ℝ)
      have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
      refine (rpow_neg_three_halves_le_inv_cube (B := Real.pi * a)
        (mul_pos Real.pi_pos (by positivity))
        (by have : (Real.pi * a) ^ 2 = Real.pi ^ 2 * (m + 1 : ℝ) ^ 2 := by dsimp [a]; ring
            linarith [sq_nonneg r])).trans ?_
      rw [show (a ^ 2)⁻¹ - ((1 + ((m + 1 : ℕ) : ℝ)) ^ 2)⁻¹ =
          (2 * a + 1) / (a ^ 2 * (a + 1) ^ 2) by
          dsimp [a]; push_cast
          have : 0 < 1 + (m : ℝ) := by positivity
          have : 0 < 1 + ((m : ℝ) + 1) := by positivity
          field_simp; ring,
        mul_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hpi3 (show 0 ≤ a ^ 3 by positivity), sq_nonneg (a - 1)])
    (by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.lt_floor_add_one r, Nat.cast_nonneg (α := ℝ) ⌊r⌋₊])
  exact ⟨hsum, by linarith⟩

private lemma tsum_inv_sq_r_sq_add_pi_sq_le (r : ℝ) (hr : 1 ≤ r) :
    Summable (fun n : ℕ ↦ ((r ^ 2 + Real.pi ^ 2 * (n + 1 : ℝ) ^ 2) ^ 2)⁻¹) ∧
      (∑' n : ℕ, ((r ^ 2 + Real.pi ^ 2 * (n + 1 : ℝ) ^ 2) ^ 2)⁻¹) ≤ 2 * (r ^ 3)⁻¹ := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hpi4 : 16 ≤ Real.pi ^ 4 := by
    have h4 : (3 : ℝ) ^ 4 < Real.pi ^ 4 :=
      pow_lt_pow_left₀ Real.pi_gt_three (by norm_num) (by decide)
    norm_num at h4; linarith
  exact summable_and_tsum_le_of_floor_split r hr0
    (f := fun n ↦ ((r ^ 2 + Real.pi ^ 2 * (n + 1 : ℝ) ^ 2) ^ 2)⁻¹)
    (g := fun n ↦ ((1 + (n : ℝ)) ^ 3)⁻¹) (B := (r ^ 4)⁻¹) (C := (r ^ 3)⁻¹)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by positivity)
    (fun _ ↦ ⟨by positivity, by field_simp; rfl, fun n ↦ inv_anti₀ (by positivity) (by
      have h2 := pow_le_pow_left₀ (by positivity)
        (show r ^ 2 ≤ r ^ 2 + Real.pi ^ 2 * (n + 1 : ℝ) ^ 2 by
          nlinarith [sq_nonneg (Real.pi * (n + 1 : ℝ))]) 2
      linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring])⟩)
    (fun m ↦ by
      set a : ℝ := 1 + (m : ℝ)
      have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have h16 : 16 * a ^ 4 ≤ (r ^ 2 + Real.pi ^ 2 * (m + 1 : ℝ) ^ 2) ^ 2 := by
        rw [show (m + 1 : ℝ) = a by dsimp [a]; ring]
        exact (mul_le_mul_of_nonneg_right hpi4 (by positivity)).trans
          (by nlinarith [sq_nonneg r, sq_nonneg (Real.pi * a)])
      refine (inv_anti₀ (by positivity) h16).trans ?_
      rw [show (a ^ 3)⁻¹ - ((1 + ((m + 1 : ℕ) : ℝ)) ^ 3)⁻¹ =
          (3 * a ^ 2 + 3 * a + 1) / (a ^ 3 * (a + 1) ^ 3) by
          dsimp [a]; push_cast
          have : 0 < 1 + (m : ℝ) := by positivity
          have : 0 < 1 + ((m : ℝ) + 1) := by positivity
          field_simp; ring,
        inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (a - 1), pow_nonneg (sub_nonneg.mpr ha1) 3])
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0 (by linarith [Nat.lt_floor_add_one r]) 3))

end Helpers

/-! ### Section 2: Periodized 3D Biot–Savart Kernel on $\mathbb{R}^2 \times \mathbb{T}$ -/

section BiotSavartKernel

/-- The $k$-th 3D Biot–Savart summand $(4\pi)^{-1} (\|y\|^2 + (z + 2\pi k)^2)^{-3/2}
(y_0, y_1, z + 2\pi k)$ for $(y, z) \in \mathbb{R}^2 \times \mathbb{R}$ and $k \in \mathbb{Z}$. -/
def biotSavart3DTerm (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (k : ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  (4 * Real.pi)⁻¹ • (‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2) ^ (-(3 / 2 : ℝ)) •
    WithLp.toLp 2 ![y 0, y 1, z + 2 * Real.pi * k]

theorem biotSavart3DTerm_def (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (k : ℤ) :
    biotSavart3DTerm y z k =
      (4 * Real.pi)⁻¹ • (‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2) ^ (-(3 / 2 : ℝ)) •
        WithLp.toLp 2 ![y 0, y 1, z + 2 * Real.pi * k] := rfl

@[simp, grind =]
theorem biotSavart3DTerm_apply_zero (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (k : ℤ) :
    biotSavart3DTerm y z k 0 =
      (4 * Real.pi)⁻¹ * ((‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2) ^ (-(3 / 2 : ℝ)) * y 0) := rfl

@[simp, grind =]
theorem biotSavart3DTerm_apply_one (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (k : ℤ) :
    biotSavart3DTerm y z k 1 =
      (4 * Real.pi)⁻¹ * ((‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2) ^ (-(3 / 2 : ℝ)) * y 1) := rfl

@[simp, grind =]
theorem biotSavart3DTerm_apply_two (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (k : ℤ) :
    biotSavart3DTerm y z k 2 =
      (4 * Real.pi)⁻¹ *
        ((‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2) ^ (-(3 / 2 : ℝ)) * (z + 2 * Real.pi * k)) := rfl

@[simp, grind =]
theorem biotSavart3DTerm_zero_zero_zero : biotSavart3DTerm 0 0 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Exact Euclidean norm $\|K_k(y, z)\| = (4\pi)^{-1} (\|y\|^2 + (z + 2\pi k)^2)^{-1}$ of a
non-singular 3D Biot–Savart summand. -/
theorem norm_biotSavart3DTerm {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ} {k : ℤ}
    (h : y ≠ 0 ∨ z + 2 * Real.pi * k ≠ 0) :
    ‖biotSavart3DTerm y z k‖ = (4 * Real.pi)⁻¹ * (‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2)⁻¹ := by
  set R : ℝ := ‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2
  have hpos : 0 < R := h.elim
    (fun hy ↦ add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hy)) (sq_nonneg _))
    (fun hz ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz))
  have hv : ‖(WithLp.toLp 2 ![y 0, y 1, z + 2 * Real.pi * k] : EuclideanSpace ℝ (Fin 3))‖ =
      R ^ (1 / 2 : ℝ) := by rw [norm_cyl_vec, Real.sqrt_eq_rpow]
  rw [biotSavart3DTerm_def, show ‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2 = R from rfl,
    norm_smul, norm_smul, hv, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (4 * Real.pi)⁻¹),
    abs_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_add hpos,
    show -(3 / 2 : ℝ) + 1 / 2 = -1 by norm_num, Real.rpow_neg_one]

/-- Inverse-square $O(k^{-2})$ comparison bound on `biotSavart3DTerm` for $|z| \le \pi |k|$ and
$k \neq 0$. -/
theorem norm_biotSavart3DTerm_le_inv_sq (y : EuclideanSpace ℝ (Fin 2)) {z : ℝ} {k : ℤ}
    (hk : k ≠ 0) (hz : |z| ≤ Real.pi * |(k : ℝ)|) :
    ‖biotSavart3DTerm y z k‖ ≤ (4 * Real.pi ^ 3)⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_cast : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hk_abs : 0 < |(k : ℝ)| := abs_pos.mpr hk_cast
  have hshift_abs := abs_shift_ge_of_abs_le hz
  rw [norm_biotSavart3DTerm (Or.inr (abs_pos.mp (lt_of_lt_of_le (by positivity) hshift_abs)))]
  have hsq : Real.pi ^ 2 * (k : ℝ) ^ 2 ≤ ‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hshift_abs 2
    rw [mul_pow, sq_abs, sq_abs] at h1; linarith [sq_nonneg ‖y‖]
  exact (mul_le_mul_of_nonneg_left
    (inv_anti₀ (mul_pos (sq_pos_of_pos hpi) (sq_pos_of_ne_zero hk_cast)) hsq)
    (by positivity)).trans_eq (by field_simp)

/-- Norm summability of `biotSavart3DTerm` whenever $(y, z) \notin \{0\} \times 2\pi\mathbb{Z}$. -/
theorem summable_norm_biotSavart3DTerm {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hyz : y ≠ 0 ∨ ∀ k : ℤ, z + 2 * Real.pi * k ≠ 0) :
    Summable (fun k : ℤ ↦ ‖biotSavart3DTerm y z k‖) := by
  rw [show (fun k : ℤ ↦ ‖biotSavart3DTerm y z k‖) =
      fun k : ℤ ↦ (4 * Real.pi)⁻¹ * (‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2)⁻¹ from
    funext fun k ↦ norm_biotSavart3DTerm (hyz.imp id fun hk ↦ hk k)]
  have hmaj : Summable (fun n : ℕ ↦ (4 * Real.pi ^ 3)⁻¹ * (((n : ℝ) + 1) ^ 2)⁻¹) :=
    ((tsum_inv_r_sq_add_pi_sq_le 0 le_rfl).1.mul_left (4 * Real.pi)⁻¹).congr
      fun n ↦ by field_simp; ring
  refine summable_int_of_nat_tail_le z (fun _ ↦ by positivity) hmaj
    (fun n hz ↦ ?_) (fun n hz ↦ ?_)
  · rw [← norm_biotSavart3DTerm (hyz.imp id fun hk ↦ hk _)]
    have hb := norm_biotSavart3DTerm_le_inv_sq y (z := z) (k := (n : ℤ) + 1) (by omega)
      (by rw [show (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; rfl,
            abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]; exact hz)
    push_cast at hb; exact hb
  · rw [← norm_biotSavart3DTerm (hyz.imp id fun hk ↦ hk _)]
    have hb := norm_biotSavart3DTerm_le_inv_sq y (z := z) (k := -((n : ℤ) + 1)) (by omega)
      (by rw [show ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((n : ℝ) + 1) by push_cast; ring,
            abs_neg, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]; exact hz)
    convert hb using 2; push_cast; ring

/-- Summability of `biotSavart3DTerm` whenever $(y, z) \notin \{0\} \times 2\pi\mathbb{Z}$. -/
theorem summable_biotSavart3DTerm {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hyz : y ≠ 0 ∨ ∀ k : ℤ, z + 2 * Real.pi * k ≠ 0) :
    Summable (biotSavart3DTerm y z) :=
  (summable_norm_biotSavart3DTerm hyz).of_norm

/-- The $2\pi$-periodized 3D Biot–Savart kernel $K(y, z) = \sum_{k \in \mathbb{Z}} K_k(y, z)$ on
$\mathbb{R}^2 \times \mathbb{T}$. -/
def cyl3BiotSavartKernel (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑' k : ℤ, biotSavart3DTerm y z k

theorem cyl3BiotSavartKernel_def (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    cyl3BiotSavartKernel y z = ∑' k : ℤ, biotSavart3DTerm y z k := rfl

/-- Component evaluation of `cyl3BiotSavartKernel` away from $\{0\} \times 2\pi\mathbb{Z}$. -/
theorem cyl3BiotSavartKernel_apply {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hyz : y ≠ 0 ∨ ∀ k : ℤ, z + 2 * Real.pi * k ≠ 0) (i : Fin 3) :
    cyl3BiotSavartKernel y z i = ∑' k : ℤ, biotSavart3DTerm y z k i :=
  (EuclideanSpace.proj i).map_tsum (summable_biotSavart3DTerm hyz)

/-- Vertical $2\pi$-periodicity $K(y, z + 2\pi) = K(y, z)$ of `cyl3BiotSavartKernel`. -/
theorem cyl3BiotSavartKernel_periodic (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    cyl3BiotSavartKernel y (z + 2 * Real.pi) = cyl3BiotSavartKernel y z := by
  rw [cyl3BiotSavartKernel_def, cyl3BiotSavartKernel_def,
    show (fun k : ℤ ↦ biotSavart3DTerm y (z + 2 * Real.pi) k) =
      fun k : ℤ ↦ biotSavart3DTerm y z (k + 1) from funext fun k ↦ by
        simp only [biotSavart3DTerm_def,
          show (z + 2 * Real.pi) + 2 * Real.pi * (k : ℝ) =
            z + 2 * Real.pi * ((k + 1 : ℤ) : ℝ) by push_cast; ring]]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq (biotSavart3DTerm y z)

/-- Oddness $K(-y, -z) = -K(y, z)$ of `cyl3BiotSavartKernel`. -/
theorem cyl3BiotSavartKernel_neg (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    cyl3BiotSavartKernel (-y) (-z) = -cyl3BiotSavartKernel y z := by
  rw [cyl3BiotSavartKernel_def, cyl3BiotSavartKernel_def, ← tsum_neg]
  have hneg : (fun k : ℤ ↦ biotSavart3DTerm (-y) (-z) k) =
      fun k : ℤ ↦ -biotSavart3DTerm y z (-k) := funext fun k ↦ by
    have hw : -z + 2 * Real.pi * (k : ℝ) = -(z + 2 * Real.pi * ((-k : ℤ) : ℝ)) := by
      push_cast; ring
    have hv : (WithLp.toLp 2 ![(-y) 0, (-y) 1, -z + 2 * Real.pi * (k : ℝ)] :
        EuclideanSpace ℝ (Fin 3)) =
        -WithLp.toLp 2 ![y 0, y 1, z + 2 * Real.pi * ((-k : ℤ) : ℝ)] := by
      ext i; fin_cases i <;> simp [hw]
    rw [biotSavart3DTerm_def, biotSavart3DTerm_def, hv, norm_neg, hw, neg_sq, smul_neg, smul_neg]
  rw [hneg]; exact (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ -biotSavart3DTerm y z k)

@[simp, grind =]
theorem cyl3BiotSavartKernel_zero_zero : cyl3BiotSavartKernel 0 0 = 0 := by
  have h := cyl3BiotSavartKernel_neg 0 0
  simp only [neg_zero] at h
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h
  simp only [PiLp.neg_apply] at hi
  rw [PiLp.zero_apply]; linarith

end BiotSavartKernel

/-! ### Section 3: Sharp Near-Field and Far-Field Decay Bounds -/

section BiotSavartDecay

/-- Global fundamental-domain bound $\|K(y, z)\| \le (\|y\|^2 + z^2)^{-1} + (\|y\| + 1)^{-1}$ for
$|z| \le \pi$ and $(y, z) \neq (0, 0)$. -/
theorem norm_cyl3BiotSavartKernel_le_inv_add_inv {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hz : |z| ≤ Real.pi) (hyz : (y, z) ≠ (0, 0)) :
    ‖cyl3BiotSavartKernel y z‖ ≤ (‖y‖ ^ 2 + z ^ 2)⁻¹ + (‖y‖ + 1)⁻¹ := by
  obtain ⟨hyz_or, _⟩ := pair_ne_zero_info hyz
  have haway : y ≠ 0 ∨ ∀ k : ℤ, z + 2 * Real.pi * k ≠ 0 :=
    hyz_or.imp id fun hz0 k ↦ z_add_two_pi_mul_ne_zero hz hz0 k
  have hsum_norm := summable_norm_biotSavart3DTerm haway
  have hmaj := tsum_inv_r_sq_add_pi_sq_le ‖y‖ (norm_nonneg y)
  have hzero_le : ‖biotSavart3DTerm y z 0‖ ≤ (‖y‖ ^ 2 + z ^ 2)⁻¹ := by
    rw [norm_biotSavart3DTerm (by simpa using hyz_or)]
    simp only [Int.cast_zero, mul_zero, add_zero]
    simpa using mul_le_mul_of_nonneg_right
      (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three] : 1 ≤ 4 * Real.pi)) (by positivity)
  have htsum := tsum_int_le_of_zero_and_nat_bound hsum_norm
    (hmaj.1.mul_left (4 * Real.pi)⁻¹) hzero_le
    (fun n ↦ by
      rw [norm_biotSavart3DTerm (haway.imp id fun hk ↦ hk _)]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (by linarith [shift_sq_ge_pi_sq_pos hz n])) (by positivity))
    (fun n ↦ by
      rw [norm_biotSavart3DTerm (haway.imp id fun hk ↦ hk _)]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (by linarith [shift_sq_ge_pi_sq_neg hz n])) (by positivity))
    (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left hmaj.2 (by positivity)))
  have h2pi : 2 * ((4 * Real.pi)⁻¹ * 4) ≤ 1 := by
    rw [show 2 * ((4 * Real.pi)⁻¹ * 4) = 2 / Real.pi by field_simp, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have htail : 2 * ((4 * Real.pi)⁻¹ * (4 * (‖y‖ + 1)⁻¹)) ≤ (‖y‖ + 1)⁻¹ := by
    linarith [mul_le_mul_of_nonneg_right h2pi (show 0 ≤ (‖y‖ + 1)⁻¹ by positivity)]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (htsum.trans (by linarith))

/-- Uniform existential form of the fundamental-domain Biot–Savart bound. -/
theorem exists_norm_cyl3BiotSavartKernel_le :
    ∃ C > 0, ∀ (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ),
      |z| ≤ Real.pi → (y, z) ≠ (0, 0) →
        ‖cyl3BiotSavartKernel y z‖ ≤ C * ((‖y‖ ^ 2 + z ^ 2)⁻¹ + (‖y‖ + 1)⁻¹) :=
  ⟨1, one_pos, fun _ _ hz hyz ↦ by simpa using norm_cyl3BiotSavartKernel_le_inv_add_inv hz hyz⟩

/-- Near-field inverse-square bound $\|K(y, z)\| \le 2 (\sqrt{\|y\|^2 + z^2})^{-2}$ for
$\sqrt{\|y\|^2 + z^2} \le 1$ and $(y, z) \neq (0, 0)$. -/
theorem norm_cyl3BiotSavartKernel_le_nearField {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hr : Real.sqrt (‖y‖ ^ 2 + z ^ 2) ≤ 1) (hyz : (y, z) ≠ (0, 0)) :
    ‖cyl3BiotSavartKernel y z‖ ≤ 2 * (Real.sqrt (‖y‖ ^ 2 + z ^ 2)) ^ (-(2 : ℝ)) := by
  obtain ⟨_, hyz_pos⟩ := pair_ne_zero_info hyz
  have hsq_le : ‖y‖ ^ 2 + z ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
    rwa [Real.sq_sqrt hyz_pos.le, one_pow] at h1
  have hz_pi : |z| ≤ Real.pi := by
    have hz1 : |z| ≤ 1 := by
      rw [← sq_le_one_iff₀ (abs_nonneg z), sq_abs]; linarith [sq_nonneg ‖y‖]
    linarith [Real.pi_gt_three]
  have hinv1 : (‖y‖ + 1)⁻¹ ≤ (‖y‖ ^ 2 + z ^ 2)⁻¹ :=
    inv_anti₀ hyz_pos (by linarith [norm_nonneg y])
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hyz_pos.le,
    show (1 / 2 : ℝ) * -(2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  linarith [norm_cyl3BiotSavartKernel_le_inv_add_inv hz_pi hyz]

/-- Near-field division form $\|K(y, z)\| \le 2 / (\|y\|^2 + z^2)$ for
$\sqrt{\|y\|^2 + z^2} \le 1$ and $(y, z) \neq (0, 0)$. -/
theorem norm_cyl3BiotSavartKernel_le_div_nearField {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hr : Real.sqrt (‖y‖ ^ 2 + z ^ 2) ≤ 1) (hyz : (y, z) ≠ (0, 0)) :
    ‖cyl3BiotSavartKernel y z‖ ≤ 2 / (‖y‖ ^ 2 + z ^ 2) := by
  obtain ⟨_, hyz_pos⟩ := pair_ne_zero_info hyz
  rw [div_eq_mul_inv, ← show (Real.sqrt (‖y‖ ^ 2 + z ^ 2)) ^ (-(2 : ℝ)) = (‖y‖ ^ 2 + z ^ 2)⁻¹ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hyz_pos.le,
      show (1 / 2 : ℝ) * -(2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]]
  exact norm_cyl3BiotSavartKernel_le_nearField hr hyz

/-- Global far-field decay bound $\|K(y, z)\| \le 3 / (\|y\| + 1)$ for
$1 \le \sqrt{\|y\|^2 + z^2}$ and $|z| \le \pi$ (valid including at $y = 0$). -/
theorem norm_cyl3BiotSavartKernel_le_div_farField {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hr : 1 ≤ Real.sqrt (‖y‖ ^ 2 + z ^ 2)) (hz : |z| ≤ Real.pi) :
    ‖cyl3BiotSavartKernel y z‖ ≤ 3 / (‖y‖ + 1) := by
  have hsq_ge : 1 ≤ ‖y‖ ^ 2 + z ^ 2 := by
    have h1 := pow_le_pow_left₀ zero_le_one hr 2
    rwa [Real.sq_sqrt (by positivity), one_pow] at h1
  have hyz : (y, z) ≠ (0, 0) := by
    rintro h0; rw [Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; norm_num at hsq_ge
  have hinv_le : (‖y‖ ^ 2 + z ^ 2)⁻¹ ≤ 2 * (‖y‖ + 1)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    by_cases hy1 : ‖y‖ ≤ 1 <;> nlinarith [sq_nonneg z]
  rw [div_eq_mul_inv]; linarith [norm_cyl3BiotSavartKernel_le_inv_add_inv hz hyz]

/-- Japanese-bracket far-field decay bound $\|K(y, z)\| \le 3 (\sqrt{1 + \|y\|^2})^{-1}$ for
$1 \le \sqrt{\|y\|^2 + z^2}$ and $|z| \le \pi$. -/
theorem norm_cyl3BiotSavartKernel_le_inv_sqrt_farField {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hr : 1 ≤ Real.sqrt (‖y‖ ^ 2 + z ^ 2)) (hz : |z| ≤ Real.pi) :
    ‖cyl3BiotSavartKernel y z‖ ≤ 3 * (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ := by
  have hsqrt_le : Real.sqrt (1 + ‖y‖ ^ 2) ≤ ‖y‖ + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg y]
  exact ((norm_cyl3BiotSavartKernel_le_div_farField hr hz).trans_eq (div_eq_mul_inv _ _)).trans
    (mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le)
      (by positivity))

/-- Horizontal inverse-norm far-field decay bound $\|K(y, z)\| \le 3 \|y\|^{-1}$ for
$1 \le \sqrt{\|y\|^2 + z^2}$, $y \neq 0$, and $|z| \le \pi$. -/
theorem norm_cyl3BiotSavartKernel_le_inv_norm_farField {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hr : 1 ≤ Real.sqrt (‖y‖ ^ 2 + z ^ 2)) (hy : y ≠ 0) (hz : |z| ≤ Real.pi) :
    ‖cyl3BiotSavartKernel y z‖ ≤ 3 * ‖y‖⁻¹ := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  exact ((norm_cyl3BiotSavartKernel_le_div_farField hr hz).trans_eq (div_eq_mul_inv _ _)).trans
    (mul_le_mul_of_nonneg_left (inv_anti₀ hy_pos (by linarith)) (by positivity))

end BiotSavartDecay

/-! ### Section 4: Periodized Newtonian Potential Hessian and First-Derivative Kernel -/

section NewtonHessian

/-- The $(i, j)$ Hessian entry $(4\pi)^{-1} (3 v_i v_j - \delta_{i j} \|v\|^2) / \|v\|^5$ of the
3D fundamental harmonic potential $(4\pi)^{-1} \|v\|^{-1}$ at $v = (y_0, y_1, z + 2\pi k)$. -/
def newtonHessian3DTerm (i j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (k : ℤ) : ℝ :=
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y 0, y 1, z + 2 * Real.pi * k]
  (4 * Real.pi)⁻¹ * (3 * v i * v j - (if i = j then ‖v‖ ^ 2 else 0)) / ‖v‖ ^ 5

theorem newtonHessian3DTerm_def (i j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (k : ℤ) :
    newtonHessian3DTerm i j y z k =
      let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y 0, y 1, z + 2 * Real.pi * k]
      (4 * Real.pi)⁻¹ * (3 * v i * v j - (if i = j then ‖v‖ ^ 2 else 0)) / ‖v‖ ^ 5 := rfl

@[simp, grind =]
theorem newtonHessian3DTerm_zero_zero_zero (i j : Fin 3) :
    newtonHessian3DTerm i j 0 0 0 = 0 := by simp [newtonHessian3DTerm_def]

/-- Symmetry $N_{i,j,k}(y, z) = N_{j,i,k}(y, z)$ of each 3D Newtonian Hessian summand. -/
theorem newtonHessian3DTerm_comm (i j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (k : ℤ) :
    newtonHessian3DTerm i j y z k = newtonHessian3DTerm j i y z k := by
  simp only [newtonHessian3DTerm_def, eq_comm (a := i)]; ring

/-- Harmonic trace-free identity $\sum_{i=0}^2 N_{i,i,k}(y, z) = 0$ of each 3D Newtonian Hessian
summand. -/
theorem sum_newtonHessian3DTerm_diag (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (k : ℤ) :
    ∑ i : Fin 3, newtonHessian3DTerm i i y z k = 0 := by
  set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y 0, y 1, z + 2 * Real.pi * k]
  have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := norm_sq_toLp_fin3 _ _ _
  rw [Fin.sum_univ_three]
  simp only [newtonHessian3DTerm_def, ↓reduceIte, ← add_div]
  change ((4 * Real.pi)⁻¹ * (3 * v 0 * v 0 - ‖v‖ ^ 2) +
      (4 * Real.pi)⁻¹ * (3 * v 1 * v 1 - ‖v‖ ^ 2) +
      (4 * Real.pi)⁻¹ * (3 * v 2 * v 2 - ‖v‖ ^ 2)) / ‖v‖ ^ 5 = 0
  rw [show (4 * Real.pi)⁻¹ * (3 * v 0 * v 0 - ‖v‖ ^ 2) +
      (4 * Real.pi)⁻¹ * (3 * v 1 * v 1 - ‖v‖ ^ 2) +
      (4 * Real.pi)⁻¹ * (3 * v 2 * v 2 - ‖v‖ ^ 2) = 0 by rw [hv_sq]; ring, zero_div]

/-- Pointwise $O(\|v\|^{-3})$ bound on `newtonHessian3DTerm` away from its singularity. -/
theorem abs_newtonHessian3DTerm_le (i j : Fin 3) {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ} {k : ℤ}
    (h : y ≠ 0 ∨ z + 2 * Real.pi * k ≠ 0) :
    |newtonHessian3DTerm i j y z k| ≤
      Real.pi⁻¹ * (‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2) ^ (-(3 / 2 : ℝ)) := by
  set R : ℝ := ‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2
  set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y 0, y 1, z + 2 * Real.pi * k]
  have hR_pos : 0 < R := h.elim
    (fun hy ↦ add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hy)) (sq_nonneg _))
    (fun hz ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz))
  have hv_sq : ‖v‖ ^ 2 = R := norm_sq_cyl_vec y (z + 2 * Real.pi * k)
  have hv_pos : 0 < ‖v‖ := by rw [norm_cyl_vec, Real.sqrt_pos]; exact hR_pos
  change |(4 * Real.pi)⁻¹ * (3 * v i * v j - (if i = j then ‖v‖ ^ 2 else 0)) / ‖v‖ ^ 5| ≤
    Real.pi⁻¹ * R ^ (-(3 / 2 : ℝ))
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi)⁻¹),
    abs_of_pos (pow_pos hv_pos 5), ← hv_sq, rpow_sq_neg_three_halves hv_pos]
  exact ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_hessian3D_num_le i j v) (by positivity))
    (by positivity)).trans_eq (by field_simp))

/-- Absolute summability of `newtonHessian3DTerm` as $O(|k|^{-3})$ away from
$\{0\} \times 2\pi\mathbb{Z}$. -/
theorem summable_abs_newtonHessian3DTerm (i j : Fin 3) {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hyz : y ≠ 0 ∨ ∀ k : ℤ, z + 2 * Real.pi * k ≠ 0) :
    Summable (fun k : ℤ ↦ |newtonHessian3DTerm i j y z k|) := by
  have hmaj : Summable (fun n : ℕ ↦ (Real.pi ^ 4)⁻¹ * (((n : ℝ) + 1) ^ 3)⁻¹) := by
    refine ((tsum_rpow_neg_three_halves_le 0 le_rfl).1.mul_left Real.pi⁻¹).congr fun n ↦ ?_
    rw [zero_pow two_ne_zero, zero_add,
      show Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 = (Real.pi * ((n : ℝ) + 1)) ^ 2 by ring,
      rpow_sq_neg_three_halves (by positivity : 0 < Real.pi * ((n : ℝ) + 1))]
    field_simp
  have htail_k : ∀ {k : ℤ} {n : ℕ}, |(k : ℝ)| = (n : ℝ) + 1 → |z| ≤ Real.pi * ((n : ℝ) + 1) →
      |newtonHessian3DTerm i j y z k| ≤ (Real.pi ^ 4)⁻¹ * (((n : ℝ) + 1) ^ 3)⁻¹ := by
    intro k n hkn hz
    have hshift := abs_shift_ge_of_abs_le (z := z) (k := k) (by rwa [hkn])
    rw [hkn] at hshift
    have hsq : (Real.pi * ((n : ℝ) + 1)) ^ 2 ≤ ‖y‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hshift 2
      rw [sq_abs] at h1; linarith [sq_nonneg ‖y‖]
    exact ((abs_newtonHessian3DTerm_le i j (hyz.imp id fun hk0 ↦ hk0 k)).trans
      (mul_le_mul_of_nonneg_left (rpow_neg_three_halves_le_inv_cube (by positivity) hsq)
        (by positivity))).trans_eq (by field_simp)
  exact summable_int_of_nat_tail_le z (fun _ ↦ abs_nonneg _) hmaj
    (fun n hz ↦ htail_k (by push_cast; exact abs_of_nonneg (by positivity)) hz)
    (fun n hz ↦ htail_k (by push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)) hz)

/-- Summability of `newtonHessian3DTerm` whenever $(y, z) \notin \{0\} \times 2\pi\mathbb{Z}$. -/
theorem summable_newtonHessian3DTerm (i j : Fin 3) {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hyz : y ≠ 0 ∨ ∀ k : ℤ, z + 2 * Real.pi * k ≠ 0) :
    Summable (newtonHessian3DTerm i j y z) :=
  (summable_abs_newtonHessian3DTerm i j hyz).of_abs

/-- The $2\pi$-periodized Newtonian potential Hessian entry
$N_{i,j}(y, z) = \sum_{k \in \mathbb{Z}} N_{i,j,k}(y, z)$ on $\mathbb{R}^2 \times \mathbb{T}$. -/
def cyl3NewtonHessian (i j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  ∑' k : ℤ, newtonHessian3DTerm i j y z k

theorem cyl3NewtonHessian_def (i j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    cyl3NewtonHessian i j y z = ∑' k : ℤ, newtonHessian3DTerm i j y z k := rfl

/-- Vertical $2\pi$-periodicity $N_{i,j}(y, z + 2\pi) = N_{i,j}(y, z)$ of `cyl3NewtonHessian`. -/
theorem cyl3NewtonHessian_periodic (i j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    cyl3NewtonHessian i j y (z + 2 * Real.pi) = cyl3NewtonHessian i j y z := by
  rw [cyl3NewtonHessian_def, cyl3NewtonHessian_def,
    show (fun k : ℤ ↦ newtonHessian3DTerm i j y (z + 2 * Real.pi) k) =
      fun k : ℤ ↦ newtonHessian3DTerm i j y z (k + 1) from funext fun k ↦ by
        simp only [newtonHessian3DTerm_def,
          show (z + 2 * Real.pi) + 2 * Real.pi * (k : ℝ) =
            z + 2 * Real.pi * ((k + 1 : ℤ) : ℝ) by push_cast; ring]]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq (newtonHessian3DTerm i j y z)

/-- Symmetry $N_{i,j}(y, z) = N_{j,i}(y, z)$ of `cyl3NewtonHessian`. -/
theorem cyl3NewtonHessian_comm (i j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    cyl3NewtonHessian i j y z = cyl3NewtonHessian j i y z := by
  simp_rw [cyl3NewtonHessian_def, newtonHessian3DTerm_comm]

/-- Evenness $N_{i,j}(-y, -z) = N_{i,j}(y, z)$ of `cyl3NewtonHessian`. -/
theorem cyl3NewtonHessian_even (i j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    cyl3NewtonHessian i j (-y) (-z) = cyl3NewtonHessian i j y z := by
  rw [cyl3NewtonHessian_def, cyl3NewtonHessian_def]
  have hev : (fun k : ℤ ↦ newtonHessian3DTerm i j (-y) (-z) k) =
      fun k : ℤ ↦ newtonHessian3DTerm i j y z (-k) := funext fun k ↦ by
    set v1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(-y) 0, (-y) 1, -z + 2 * Real.pi * k]
    set v2 : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![y 0, y 1, z + 2 * Real.pi * ((-k : ℤ) : ℝ)]
    have hv : v1 = -v2 := by ext m; (fin_cases m <;> simp [v1, v2]); ring
    change (4 * Real.pi)⁻¹ * (3 * v1 i * v1 j - (if i = j then ‖v1‖ ^ 2 else 0)) / ‖v1‖ ^ 5 =
      (4 * Real.pi)⁻¹ * (3 * v2 i * v2 j - (if i = j then ‖v2‖ ^ 2 else 0)) / ‖v2‖ ^ 5
    rw [hv, norm_neg, PiLp.neg_apply, PiLp.neg_apply]; ring
  rw [hev]; exact (Equiv.neg ℤ).tsum_eq (newtonHessian3DTerm i j y z)

/-- Harmonic trace-free identity $\sum_{i=0}^2 N_{i,i}(y, z) = 0$ away from
$\{0\} \times 2\pi\mathbb{Z}$. -/
theorem sum_cyl3NewtonHessian_diag {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hyz : y ≠ 0 ∨ ∀ k : ℤ, z + 2 * Real.pi * k ≠ 0) :
    ∑ i : Fin 3, cyl3NewtonHessian i i y z = 0 := by
  simp_rw [cyl3NewtonHessian_def]
  rw [← Summable.tsum_finsetSum (fun i _ ↦ summable_newtonHessian3DTerm i i hyz)]
  simp [sum_newtonHessian3DTerm_diag]

/-- Global fundamental-domain bound
$|N_{i,j}(y, z)| \le (\|y\|^2 + z^2)^{-3/2} + 6 (\|y\| + 1)^{-2}$ for $|z| \le \pi$ and
$(y, z) \neq (0, 0)$. -/
theorem abs_cyl3NewtonHessian_le (i j : Fin 3) {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hz : |z| ≤ Real.pi) (hyz : (y, z) ≠ (0, 0)) :
    |cyl3NewtonHessian i j y z| ≤
      (‖y‖ ^ 2 + z ^ 2) ^ (-(3 / 2 : ℝ)) + 6 * (‖y‖ + 1) ^ (-(2 : ℝ)) := by
  obtain ⟨hyz_or, _⟩ := pair_ne_zero_info hyz
  have haway : y ≠ 0 ∨ ∀ k : ℤ, z + 2 * Real.pi * k ≠ 0 :=
    hyz_or.imp id fun hz0 k ↦ z_add_two_pi_mul_ne_zero hz hz0 k
  have hsum_abs := summable_abs_newtonHessian3DTerm i j haway
  have hmaj := tsum_rpow_neg_three_halves_le ‖y‖ (norm_nonneg y)
  have hrpow_anti : ∀ {A B : ℝ}, 0 < B → B ≤ A → A ^ (-(3 / 2 : ℝ)) ≤ B ^ (-(3 / 2 : ℝ)) :=
    fun hB hBA ↦ by
      rw [Real.rpow_neg (hB.le.trans hBA), Real.rpow_neg hB.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hB _) (Real.rpow_le_rpow hB.le hBA (by positivity))
  have hzero_le : |newtonHessian3DTerm i j y z 0| ≤ (‖y‖ ^ 2 + z ^ 2) ^ (-(3 / 2 : ℝ)) := by
    have h0 := abs_newtonHessian3DTerm_le i j (k := 0) (by simpa using hyz_or)
    simp only [Int.cast_zero, mul_zero, add_zero] at h0
    have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    exact h0.trans (by simpa using mul_le_mul_of_nonneg_right hpi1 (by positivity))
  have htsum := tsum_int_le_of_zero_and_nat_bound hsum_abs (hmaj.1.mul_left Real.pi⁻¹) hzero_le
    (fun n ↦ (abs_newtonHessian3DTerm_le i j (haway.imp id fun hk ↦ hk _)).trans
      (mul_le_mul_of_nonneg_left
        (hrpow_anti (by positivity) (by linarith [shift_sq_ge_pi_sq_pos hz n])) (by positivity)))
    (fun n ↦ (abs_newtonHessian3DTerm_le i j (haway.imp id fun hk ↦ hk _)).trans
      (mul_le_mul_of_nonneg_left
        (hrpow_anti (by positivity) (by linarith [shift_sq_ge_pi_sq_neg hz n])) (by positivity)))
    (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left hmaj.2 (by positivity)))
  have h16pi : 2 * (Real.pi⁻¹ * 8) ≤ 6 := by
    rw [show 2 * (Real.pi⁻¹ * 8) = 16 / Real.pi by field_simp; ring, div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  have htail_le : 2 * (Real.pi⁻¹ * (8 * ((‖y‖ + 1) ^ 2)⁻¹)) ≤ 6 * (‖y‖ + 1) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith [mul_le_mul_of_nonneg_right h16pi (show 0 ≤ ((‖y‖ + 1) ^ 2)⁻¹ by positivity)]
  have habs_tsum : |cyl3NewtonHessian i j y z| ≤ ∑' k : ℤ, |newtonHessian3DTerm i j y z k| := by
    simpa [cyl3NewtonHessian_def, Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := newtonHessian3DTerm i j y z)
        (by simpa [Real.norm_eq_abs] using hsum_abs)
  linarith

/-- Near-field inverse-cube bound $|N_{i,j}(y, z)| \le 7 (\|y\|^2 + z^2)^{-3/2}$ for
$0 < \sqrt{\|y\|^2 + z^2} \le 1$. -/
theorem abs_cyl3NewtonHessian_le_nearField (i j : Fin 3) {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hr_pos : 0 < Real.sqrt (‖y‖ ^ 2 + z ^ 2)) (hr_le : Real.sqrt (‖y‖ ^ 2 + z ^ 2) ≤ 1) :
    |cyl3NewtonHessian i j y z| ≤ 7 * (‖y‖ ^ 2 + z ^ 2) ^ (-(3 / 2 : ℝ)) := by
  have hsq_pos : 0 < ‖y‖ ^ 2 + z ^ 2 := Real.sqrt_pos.mp hr_pos
  have hyz : (y, z) ≠ (0, 0) := by
    rintro h0; rw [Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; norm_num at hsq_pos
  have hsq_le : ‖y‖ ^ 2 + z ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_le 2
    rwa [Real.sq_sqrt hsq_pos.le, one_pow] at h1
  have hz_pi : |z| ≤ Real.pi := by
    have hz1 : |z| ≤ 1 := by
      rw [← sq_le_one_iff₀ (abs_nonneg z), sq_abs]; linarith [sq_nonneg ‖y‖]
    linarith [Real.pi_gt_three]
  have h1_le : 1 ≤ (‖y‖ ^ 2 + z ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hsq_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hsq_pos _)]
    exact Real.rpow_le_one hsq_pos.le hsq_le (by positivity)
  have hy_le : (‖y‖ + 1) ^ (-(2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [norm_nonneg y]) (by positivity))
  linarith [abs_cyl3NewtonHessian_le i j hz_pi hyz]

/-- Far-field inverse-square bound $|N_{i,j}(y, z)| \le 10 (\|y\| + 1)^{-2}$ for
$1 \le \sqrt{\|y\|^2 + z^2}$ and $|z| \le \pi$. -/
theorem abs_cyl3NewtonHessian_le_farField (i j : Fin 3) {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hr : 1 ≤ Real.sqrt (‖y‖ ^ 2 + z ^ 2)) (hz : |z| ≤ Real.pi) :
    |cyl3NewtonHessian i j y z| ≤ 10 * (‖y‖ + 1) ^ (-(2 : ℝ)) := by
  have hsq_ge : 1 ≤ ‖y‖ ^ 2 + z ^ 2 := by
    have h1 := pow_le_pow_left₀ zero_le_one hr 2
    rwa [Real.sq_sqrt (by positivity), one_pow] at h1
  have hyz : (y, z) ≠ (0, 0) := by
    rintro h0; rw [Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; norm_num at hsq_ge
  have h0_le : (‖y‖ ^ 2 + z ^ 2) ^ (-(3 / 2 : ℝ)) ≤ 4 * (‖y‖ + 1) ^ (-(2 : ℝ)) := by
    rw [show (‖y‖ + 1) ^ (-(2 : ℝ)) = ((‖y‖ + 1) ^ 2)⁻¹ by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]]
    by_cases hy1 : ‖y‖ ≤ 1
    · refine (by rw [Real.rpow_neg (by positivity)]
                 exact inv_le_one_of_one_le₀ (Real.one_le_rpow hsq_ge (by positivity)) :
          (‖y‖ ^ 2 + z ^ 2) ^ (-(3 / 2 : ℝ)) ≤ 1).trans ?_
      rw [inv_eq_one_div, mul_one_div, one_le_div (by positivity)]; nlinarith [norm_nonneg y]
    · push Not at hy1
      refine ((rpow_neg_three_halves_le_inv_cube (B := ‖y‖) (by positivity)
        (by linarith [sq_nonneg z])).trans
        (inv_anti₀ (by positivity) (show ‖y‖ ^ 2 ≤ ‖y‖ ^ 3 by nlinarith))).trans ?_
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  linarith [abs_cyl3NewtonHessian_le i j hz hyz]

/-- Horizontal inverse-square far-field bound $|N_{i,j}(y, z)| \le 10 \|y\|^{-2}$ for
$1 \le \sqrt{\|y\|^2 + z^2}$, $y \neq 0$, and $|z| \le \pi$. -/
theorem abs_cyl3NewtonHessian_le_inv_sq_farField (i j : Fin 3) {y : EuclideanSpace ℝ (Fin 2)}
    {z : ℝ} (hr : 1 ≤ Real.sqrt (‖y‖ ^ 2 + z ^ 2)) (hy : y ≠ 0) (hz : |z| ≤ Real.pi) :
    |cyl3NewtonHessian i j y z| ≤ 10 * ‖y‖ ^ (-(2 : ℝ)) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine (abs_cyl3NewtonHessian_le_farField i j hr hz).trans (mul_le_mul_of_nonneg_left ?_
    (by positivity))
  rw [Real.rpow_neg (by positivity), Real.rpow_neg hy_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos _)
    (Real.rpow_le_rpow hy_pos.le (by linarith) (by positivity))

/-- The $j$-th spatial partial derivative kernel $\partial_j K(y, z)$ of `cyl3BiotSavartKernel`,
whose $i$-th component equals $-N_{i,j}(y, z)$. -/
def cyl3BiotSavartGradKernel (j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ -cyl3NewtonHessian i j y z

theorem cyl3BiotSavartGradKernel_def (j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    cyl3BiotSavartGradKernel j y z =
      WithLp.toLp 2 fun i : Fin 3 ↦ -cyl3NewtonHessian i j y z := rfl

@[simp, grind =]
theorem cyl3BiotSavartGradKernel_apply (j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (i : Fin 3) :
    cyl3BiotSavartGradKernel j y z i = -cyl3NewtonHessian i j y z := rfl

/-- Series representation of `cyl3BiotSavartGradKernel` away from $\{0\} \times 2\pi\mathbb{Z}$. -/
theorem cyl3BiotSavartGradKernel_eq_tsum (j : Fin 3) {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hyz : y ≠ 0 ∨ ∀ k : ℤ, z + 2 * Real.pi * k ≠ 0) :
    cyl3BiotSavartGradKernel j y z =
      ∑' k : ℤ, WithLp.toLp 2 fun i : Fin 3 ↦ -newtonHessian3DTerm i j y z k := by
  have hsum_vec : Summable
      (fun k : ℤ ↦ (WithLp.toLp 2 fun i : Fin 3 ↦ -newtonHessian3DTerm i j y z k :
        EuclideanSpace ℝ (Fin 3))) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_sum fun i (_ : i ∈ Finset.univ) ↦ summable_abs_newtonHessian3DTerm i j hyz))
    set w : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i : Fin 3 ↦ -newtonHessian3DTerm i j y z k
    rw [← Real.sqrt_sq (norm_nonneg w), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    exact (Real.sqrt_le_sqrt (show w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (|w 0| + |w 1| + |w 2|) ^ 2 by
      nlinarith [sq_abs (w 0), sq_abs (w 1), sq_abs (w 2),
        abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)])).trans
      (by rw [Real.sqrt_sq (by positivity)]; simp [w, add_assoc])
  ext i
  have hproj := (EuclideanSpace.proj i).map_tsum hsum_vec
  change (∑' k : ℤ, (WithLp.toLp 2 fun m : Fin 3 ↦ -newtonHessian3DTerm m j y z k :
      EuclideanSpace ℝ (Fin 3))) i = ∑' k : ℤ, -newtonHessian3DTerm i j y z k at hproj
  rw [cyl3BiotSavartGradKernel_apply, hproj, cyl3NewtonHessian_def, tsum_neg]

/-- Vertical $2\pi$-periodicity of `cyl3BiotSavartGradKernel`. -/
theorem cyl3BiotSavartGradKernel_periodic (j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    cyl3BiotSavartGradKernel j y (z + 2 * Real.pi) = cyl3BiotSavartGradKernel j y z := by
  ext i; simp [cyl3NewtonHessian_periodic]

private lemma norm_cyl3BiotSavartGradKernel_le_two_mul {j : Fin 3}
    {y : EuclideanSpace ℝ (Fin 2)} {z B : ℝ} (hB : 0 ≤ B)
    (hcoord : ∀ i : Fin 3, |cyl3NewtonHessian i j y z| ≤ B) :
    ‖cyl3BiotSavartGradKernel j y z‖ ≤ 2 * B := by
  have hc : ∀ i : Fin 3, cyl3NewtonHessian i j y z ^ 2 ≤ B ^ 2 := fun i ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * B)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [cyl3BiotSavartGradKernel_apply, neg_sq]; nlinarith [hc 0, hc 1, hc 2]

/-- Near-field $O(|y|^{-3})$ decay bound on `cyl3BiotSavartGradKernel` for
$0 < \sqrt{\|y\|^2 + z^2} \le 1$. -/
theorem norm_cyl3BiotSavartGradKernel_le_nearField (j : Fin 3) {y : EuclideanSpace ℝ (Fin 2)}
    {z : ℝ} (hr_pos : 0 < Real.sqrt (‖y‖ ^ 2 + z ^ 2))
    (hr_le : Real.sqrt (‖y‖ ^ 2 + z ^ 2) ≤ 1) :
    ‖cyl3BiotSavartGradKernel j y z‖ ≤ 14 * (‖y‖ ^ 2 + z ^ 2) ^ (-(3 / 2 : ℝ)) := by
  linarith [norm_cyl3BiotSavartGradKernel_le_two_mul (j := j) (y := y) (z := z)
    (B := 7 * (‖y‖ ^ 2 + z ^ 2) ^ (-(3 / 2 : ℝ))) (by positivity)
    (fun i ↦ abs_cyl3NewtonHessian_le_nearField i j hr_pos hr_le)]

/-- Global far-field $O((\|y\| + 1)^{-2})$ decay bound on `cyl3BiotSavartGradKernel` for
$1 \le \sqrt{\|y\|^2 + z^2}$ and $|z| \le \pi$. -/
theorem norm_cyl3BiotSavartGradKernel_le_farField (j : Fin 3) {y : EuclideanSpace ℝ (Fin 2)}
    {z : ℝ} (hr : 1 ≤ Real.sqrt (‖y‖ ^ 2 + z ^ 2)) (hz : |z| ≤ Real.pi) :
    ‖cyl3BiotSavartGradKernel j y z‖ ≤ 20 * (‖y‖ + 1) ^ (-(2 : ℝ)) := by
  linarith [norm_cyl3BiotSavartGradKernel_le_two_mul (j := j) (y := y) (z := z)
    (B := 10 * (‖y‖ + 1) ^ (-(2 : ℝ))) (by positivity)
    (fun i ↦ abs_cyl3NewtonHessian_le_farField i j hr hz)]

/-- Horizontal $O(\|y\|^{-2})$ far-field decay bound on `cyl3BiotSavartGradKernel` for
$1 \le \sqrt{\|y\|^2 + z^2}$, $y \neq 0$, and $|z| \le \pi$. -/
theorem norm_cyl3BiotSavartGradKernel_le_inv_sq_farField (j : Fin 3)
    {y : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hr : 1 ≤ Real.sqrt (‖y‖ ^ 2 + z ^ 2)) (hy : y ≠ 0)
    (hz : |z| ≤ Real.pi) :
    ‖cyl3BiotSavartGradKernel j y z‖ ≤ 20 * ‖y‖ ^ (-(2 : ℝ)) := by
  linarith [norm_cyl3BiotSavartGradKernel_le_two_mul (j := j) (y := y) (z := z)
    (B := 10 * ‖y‖ ^ (-(2 : ℝ))) (by positivity)
    (fun i ↦ abs_cyl3NewtonHessian_le_inv_sq_farField i j hr hy hz)]

private lemma abs_hessian3D_vec_sub_le (i j : Fin 3) (v1 v0 : EuclideanSpace ℝ (Fin 3))
    {R : ℝ} (hR : 0 < R) (hv0 : R ≤ ‖v0‖) (hv1 : R ≤ ‖v1‖) (hdiff : ‖v1 - v0‖ ≤ 18 * R) :
    |(4 * Real.pi)⁻¹ * (3 * v1 i * v1 j - (if i = j then ‖v1‖ ^ 2 else 0)) / ‖v1‖ ^ 5 -
      (4 * Real.pi)⁻¹ * (3 * v0 i * v0 j - (if i = j then ‖v0‖ ^ 2 else 0)) / ‖v0‖ ^ 5| ≤
        4000 * ‖v1 - v0‖ * (R ^ 4)⁻¹ := by
  set a : ℝ := ‖v0‖; set b : ℝ := ‖v1‖; set d : ℝ := ‖v1 - v0‖
  set P1 : ℝ := 3 * v1 i * v1 j - (if i = j then b ^ 2 else 0)
  set P0 : ℝ := 3 * v0 i * v0 j - (if i = j then a ^ 2 else 0)
  have ha_pos : 0 < a := hR.trans_le hv0
  have hb_pos : 0 < b := hR.trans_le hv1
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hab_diff : |a - b| ≤ d := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le v1 v0
  have ha_le_b : a ≤ 19 * b := by
    have htri := norm_le_insert' v0 v1; rw [norm_sub_rev] at htri; linarith
  have hb_le_a : b ≤ 19 * a := by linarith [norm_le_insert' v1 v0]
  have hP0_le : |P0| ≤ 4 * a ^ 2 := abs_hessian3D_num_le i j v0
  have hP_diff : |P1 - P0| ≤ 80 * d * b := by
    have hdi : |v1 i - v0 i| ≤ d := by
      simpa [PiLp.sub_apply] using abs_coord_le_norm_fin3 (v1 - v0) i
    have hdj : |v1 j - v0 j| ≤ d := by
      simpa [PiLp.sub_apply] using abs_coord_le_norm_fin3 (v1 - v0) j
    have hprod_diff : |v1 i * v1 j - v0 i * v0 j| ≤ d * (b + a) := by
      rw [show v1 i * v1 j - v0 i * v0 j = (v1 i - v0 i) * v1 j + v0 i * (v1 j - v0 j) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul hdi (abs_coord_le_norm_fin3 v1 j) (abs_nonneg _) hd_nn,
        mul_le_mul (abs_coord_le_norm_fin3 v0 i) hdj (abs_nonneg _) ha_pos.le]
    have hsq_diff :
        |(if i = j then b ^ 2 else 0) - (if i = j then a ^ 2 else 0)| ≤ d * (b + a) := by
      split_ifs
      · rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul, abs_sub_comm,
          abs_of_pos (by positivity : 0 < b + a)]
        exact mul_le_mul_of_nonneg_right hab_diff (by positivity)
      · simp only [sub_self, abs_zero]; positivity
    have hcomb : |P1 - P0| ≤ 4 * (d * (b + a)) := by
      rw [show P1 - P0 = 3 * (v1 i * v1 j - v0 i * v0 j) -
        ((if i = j then b ^ 2 else 0) - (if i = j then a ^ 2 else 0)) by dsimp [P1, P0]; ring]
      have hs := abs_sub (3 * (v1 i * v1 j - v0 i * v0 j))
        ((if i = j then b ^ 2 else 0) - (if i = j then a ^ 2 else 0))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hs; linarith
    linarith [mul_le_mul_of_nonneg_left (show b + a ≤ 20 * b by linarith) hd_nn]
  set S5 : ℝ := a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4
  have hpow5_sum : S5 ≤ 7259 * (a ^ 3 * b) := by
    dsimp [S5]
    linarith [mul_le_mul_of_nonneg_right ha_le_b (show 0 ≤ a ^ 3 by positivity),
      mul_le_mul_of_nonneg_right hb_le_a (show 0 ≤ a ^ 2 * b by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb_pos.le hb_le_a 2)
        (show 0 ≤ a * b by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb_pos.le hb_le_a 3) hb_pos.le]
  rw [show (4 * Real.pi)⁻¹ * P1 / b ^ 5 - (4 * Real.pi)⁻¹ * P0 / a ^ 5 =
      (4 * Real.pi)⁻¹ * ((P1 - P0) / b ^ 5 + P0 * (a ^ 5 - b ^ 5) / (a ^ 5 * b ^ 5)) by
        field_simp; ring,
    abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi)⁻¹)]
  have hbR4 : (b ^ 4)⁻¹ ≤ (R ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hR.le hv1 4)
  have hterm1 : |(P1 - P0) / b ^ 5| ≤ 80 * d * (R ^ 4)⁻¹ := by
    rw [abs_div, abs_of_pos (pow_pos hb_pos 5)]
    exact ((div_le_div_of_nonneg_right hP_diff (by positivity)).trans_eq (by field_simp)).trans
      (mul_le_mul_of_nonneg_left hbR4 (by positivity))
  have hS5_pos : 0 < S5 := by dsimp [S5]; positivity
  have hterm2 : |P0 * (a ^ 5 - b ^ 5) / (a ^ 5 * b ^ 5)| ≤ 29036 * d * (R ^ 4)⁻¹ := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < a ^ 5 * b ^ 5),
      show a ^ 5 - b ^ 5 = (a - b) * S5 by dsimp [S5]; ring, abs_mul, abs_of_pos hS5_pos]
    have hm1 := mul_le_mul hP0_le hab_diff (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul (show |P0| * |a - b| ≤ 4 * a ^ 2 * d by linarith)
      hpow5_sum (by positivity) (by positivity)
    exact ((div_le_div_of_nonneg_right
        (show |P0| * (|a - b| * S5) ≤ 29036 * d * (a ^ 5 * b) by linarith)
        (by positivity)).trans_eq (by field_simp)).trans
      (mul_le_mul_of_nonneg_left hbR4 (by positivity))
  have hsum_abs :
      |(P1 - P0) / b ^ 5 + P0 * (a ^ 5 - b ^ 5) / (a ^ 5 * b ^ 5)| ≤ 29116 * d * (R ^ 4)⁻¹ :=
    (abs_add_le _ _).trans (by linarith)
  have h4pi : (4 * Real.pi)⁻¹ * 29116 ≤ 4000 := by
    rw [inv_mul_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
  linarith [mul_le_mul_of_nonneg_right h4pi (show 0 ≤ d * (R ^ 4)⁻¹ by positivity),
    mul_le_mul_of_nonneg_left hsum_abs (show 0 ≤ (4 * Real.pi)⁻¹ by positivity)]

/-- Far-field $O(\|x_0 - y\|^{-3})$ difference decay bound for `cyl3NewtonHessian` whenever
$\|x - x_0\| \le 3 / 2$ and $2 \le \|y - x_0\|$. -/
theorem abs_cyl3NewtonHessian_sub_le (i j : Fin 3) {x x₀ y : EuclideanSpace ℝ (Fin 2)}
    (z z₀ w : ℝ) (hx : ‖x - x₀‖ ≤ 3 / 2) (hy : 2 ≤ ‖y - x₀‖) :
    |cyl3NewtonHessian i j (x - y) (z - w) - cyl3NewtonHessian i j (x₀ - y) (z₀ - w)| ≤
      46080000 * ‖x₀ - y‖ ^ (-(3 : ℝ)) := by
  set r : ℝ := ‖x₀ - y‖
  have hr2 : 2 ≤ r := by dsimp [r]; rwa [norm_sub_rev]
  have hr_pos : 0 < r := by positivity
  have hxy_ge : r / 4 ≤ ‖x - y‖ := by
    have h1 := norm_sub_norm_le (x₀ - y) (x₀ - x)
    rw [show (x₀ - y) - (x₀ - x) = x - y by abel, norm_sub_rev x₀ x] at h1; linarith
  obtain ⟨m1, hm1⟩ := exists_shift_two_pi_abs_le_pi (z - w)
  obtain ⟨m0, hm0⟩ := exists_shift_two_pi_abs_le_pi (z₀ - w)
  set s1 : ℝ := (z - w) + 2 * Real.pi * (m1 : ℝ)
  set s0 : ℝ := (z₀ - w) + 2 * Real.pi * (m0 : ℝ)
  have hper1 : cyl3NewtonHessian i j (x - y) s1 = cyl3NewtonHessian i j (x - y) (z - w) := by
    simpa [s1, mul_comm] using
      (Function.Periodic.int_mul (cyl3NewtonHessian_periodic i j (x - y)) m1 (z - w))
  have hper0 : cyl3NewtonHessian i j (x₀ - y) s0 = cyl3NewtonHessian i j (x₀ - y) (z₀ - w) := by
    simpa [s0, mul_comm] using
      (Function.Periodic.int_mul (cyl3NewtonHessian_periodic i j (x₀ - y)) m0 (z₀ - w))
  rw [← hper1, ← hper0, cyl3NewtonHessian_def, cyl3NewtonHessian_def]
  have hsum1 := summable_newtonHessian3DTerm i j (y := x - y) (z := s1)
    (Or.inl (norm_pos_iff.mp (by linarith)))
  have hsum0 := summable_newtonHessian3DTerm i j (y := x₀ - y) (z := s0)
    (Or.inl (norm_pos_iff.mp hr_pos))
  rw [← hsum1.tsum_sub hsum0]
  have hdiff_abs_sum := (hsum1.sub hsum0).abs
  have hterm_le : ∀ k : ℤ,
      |newtonHessian3DTerm i j (x - y) s1 k - newtonHessian3DTerm i j (x₀ - y) s0 k| ≤
        9216000 * ((r ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2) ^ 2)⁻¹ := fun k ↦ by
    set R : ℝ := Real.sqrt ((1 / 16 : ℝ) * (r ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2))
    have hR_sq : R ^ 2 = (1 / 16 : ℝ) * (r ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2) :=
      Real.sq_sqrt (by positivity)
    have hR_ge_half : (1 / 2 : ℝ) ≤ R := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.pi * (k : ℝ))])
    set v1 : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![(x - y) 0, (x - y) 1, s1 + 2 * Real.pi * k]
    set v0 : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![(x₀ - y) 0, (x₀ - y) 1, s0 + 2 * Real.pi * k]
    have hv0_ge : R ≤ ‖v0‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v0)]
      refine Real.sqrt_le_sqrt ?_
      rw [norm_sq_cyl_vec]
      have h1 := shift_sq_ge_pi_sq_int hm0 k; dsimp [r] at *; linarith [sq_nonneg ‖x₀ - y‖]
    have hv1_ge : R ≤ ‖v1‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v1)]
      refine Real.sqrt_le_sqrt ?_
      rw [norm_sq_cyl_vec]
      nlinarith [shift_sq_ge_pi_sq_int hm1 k, pow_le_pow_left₀ (by positivity) hxy_ge 2]
    have hv_diff_le : ‖v1 - v0‖ ≤ 9 := by
      rw [show v1 - v0 = WithLp.toLp 2 ![(x - x₀) 0, (x - x₀) 1, s1 - s0] by
          ext m; fin_cases m <;> simp [v1, v0],
        norm_cyl_vec, Real.sqrt_le_left (by norm_num)]
      have hs_diff : |s1 - s0| ≤ 8 := by linarith [abs_sub s1 s0, Real.pi_lt_four]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hs_diff 2
      rw [sq_abs] at h1; linarith [pow_le_pow_left₀ (norm_nonneg _) hx 2]
    have hR4 : (R ^ 4)⁻¹ = 256 * ((r ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2) ^ 2)⁻¹ := by
      rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, hR_sq]; field_simp; ring
    calc |newtonHessian3DTerm i j (x - y) s1 k - newtonHessian3DTerm i j (x₀ - y) s0 k|
        ≤ 4000 * ‖v1 - v0‖ * (R ^ 4)⁻¹ :=
          abs_hessian3D_vec_sub_le i j v1 v0 (by linarith) hv0_ge hv1_ge (by linarith)
      _ ≤ 4000 * 9 * (R ^ 4)⁻¹ := by gcongr
      _ = 9216000 * ((r ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2) ^ 2)⁻¹ := by rw [hR4]; ring
  have hmaj := tsum_inv_sq_r_sq_add_pi_sq_le r (by linarith)
  have hzero_le :
      |newtonHessian3DTerm i j (x - y) s1 0 - newtonHessian3DTerm i j (x₀ - y) s0 0| ≤
        9216000 * (r ^ 3)⁻¹ :=
    (hterm_le 0).trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (by
        simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, add_zero]
        nlinarith)) (by norm_num))
  have htsum := tsum_int_le_of_zero_and_nat_bound hdiff_abs_sum (hmaj.1.mul_left 9216000) hzero_le
    (fun n ↦ by
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hterm_le ((n : ℤ) + 1))
    (fun n ↦ by
      have h := hterm_le (-((n : ℤ) + 1))
      rwa [show ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 = ((n : ℝ) + 1) ^ 2 by push_cast; ring] at h)
    (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left hmaj.2 (by norm_num)))
  have habs_tsum : |∑' k : ℤ,
      (newtonHessian3DTerm i j (x - y) s1 k - newtonHessian3DTerm i j (x₀ - y) s0 k)| ≤
      ∑' k : ℤ, |newtonHessian3DTerm i j (x - y) s1 k - newtonHessian3DTerm i j (x₀ - y) s0 k| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun k ↦ newtonHessian3DTerm i j (x - y) s1 k - newtonHessian3DTerm i j (x₀ - y) s0 k)
      (by simpa [Real.norm_eq_abs] using hdiff_abs_sum)
  rw [Real.rpow_neg hr_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  linarith

/-- Uniform existential form of the far-field Newtonian Hessian difference bound. -/
theorem exists_abs_cyl3NewtonHessian_sub_le :
    ∃ C > 0, ∀ (i j : Fin 3) (x x₀ y : EuclideanSpace ℝ (Fin 2)) (z z₀ w : ℝ),
      ‖x - x₀‖ ≤ 3 / 2 → 2 ≤ ‖y - x₀‖ →
        |cyl3NewtonHessian i j (x - y) (z - w) - cyl3NewtonHessian i j (x₀ - y) (z₀ - w)| ≤
          C * ‖x₀ - y‖ ^ (-(3 : ℝ)) :=
  ⟨46080000, by norm_num, fun i j _ _ _ z z₀ w hx hy ↦
    abs_cyl3NewtonHessian_sub_le i j z z₀ w hx hy⟩

end NewtonHessian

/-! ### Section 5: Vertical-Axis Counterexample and Nontriviality Witnesses -/

section Witnesses

/-- At $(y, z) = (0, \pi / 2)$, the vertical component of `cyl3BiotSavartKernel` is positive. -/
theorem cyl3BiotSavartKernel_zero_pi_div_two_apply_two_pos :
    0 < cyl3BiotSavartKernel 0 (Real.pi / 2) 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have haway : (0 : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∨
      ∀ k : ℤ, Real.pi / 2 + 2 * Real.pi * k ≠ 0 :=
    Or.inr (z_add_two_pi_mul_ne_zero (by rw [abs_of_pos (by positivity)]; linarith) (by positivity))
  rw [cyl3BiotSavartKernel_apply haway 2]
  let f : ℤ → ℝ := fun k ↦ biotSavart3DTerm 0 (Real.pi / 2) k 2
  have hsum_coord : Summable f :=
    (EuclideanSpace.proj (2 : Fin 3)).summable (summable_biotSavart3DTerm haway)
  have hf_nat : Summable (fun n : ℕ ↦ f n) := hsum_coord.comp_injective Nat.cast_injective
  have hf_neg : Summable (fun n : ℕ ↦ f (-(n + 1))) :=
    hsum_coord.comp_injective fun _ _ hab ↦ by omega
  change 0 < ∑' k : ℤ, f k
  rw [tsum_of_nat_of_neg_add_one (f := f) hf_nat hf_neg, ← hf_nat.tsum_add hf_neg]
  have hrpow_pos : ∀ {u : ℝ}, 0 < u → (u ^ 2) ^ (-(3 / 2 : ℝ)) * u = (u ^ 2)⁻¹ := fun hu ↦ by
    rw [rpow_sq_neg_three_halves hu]; field_simp
  have hrpow_neg : ∀ {u : ℝ}, u < 0 → (u ^ 2) ^ (-(3 / 2 : ℝ)) * u = -(u ^ 2)⁻¹ := fun hu ↦ by
    have h := hrpow_pos (neg_pos.mpr hu); rw [neg_sq] at h; linarith
  have hpair_eq : ∀ n : ℕ, f n + f (-(n + 1)) =
      (Real.pi ^ 3)⁻¹ * (((4 * (n : ℝ) + 1) ^ 2)⁻¹ - ((4 * (n : ℝ) + 3) ^ 2)⁻¹) := fun n ↦ by
    dsimp [f]
    have hw_pos : 0 < Real.pi / 2 + 2 * Real.pi * (n : ℝ) := by positivity
    have hw_neg : Real.pi / 2 + 2 * Real.pi * (((-(n : ℤ) - 1 : ℤ)) : ℝ) < 0 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show (-(n + 1 : ℤ) : ℤ) = -(n : ℤ) - 1 by omega]
    simp only [norm_zero, zero_pow two_ne_zero, zero_add, Int.cast_natCast]
    rw [hrpow_pos hw_pos, hrpow_neg hw_neg,
      show Real.pi / 2 + 2 * Real.pi * (n : ℝ) = (Real.pi / 2) * (4 * (n : ℝ) + 1) by ring,
      show Real.pi / 2 + 2 * Real.pi * ((-(n : ℤ) - 1 : ℤ) : ℝ) =
        -(Real.pi / 2) * (4 * (n : ℝ) + 3) by push_cast; ring]
    field_simp; ring
  have hpair_nn : ∀ n : ℕ, 0 ≤ f n + f (-(n + 1)) := fun n ↦ by
    rw [hpair_eq n]
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (inv_anti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])))
  have hpair_zero : 0 < f ((0 : ℕ) : ℤ) + f (-(((0 : ℕ) : ℤ) + 1)) := by
    rw [hpair_eq 0]; simp only [Nat.cast_zero, mul_zero, zero_add]
    exact mul_pos (by positivity) (by norm_num)
  exact (hf_nat.add hf_neg).tsum_pos hpair_nn 0 hpair_zero

/-- At $(y, z) = (0, \pi / 2)$, `cyl3BiotSavartKernel` is nonzero even though
$\sqrt{\|0\|^2 + (\pi / 2)^2} = \pi / 2 \ge 1$ and $\|0\| = 0$. -/
theorem cyl3BiotSavartKernel_zero_pi_div_two_ne_zero :
    cyl3BiotSavartKernel 0 (Real.pi / 2) ≠ 0 := fun h0 ↦ by
  have h2 : cyl3BiotSavartKernel 0 (Real.pi / 2) 2 = 0 := by simp [h0]
  linarith [cyl3BiotSavartKernel_zero_pi_div_two_apply_two_pos]

/-- Refutation of the unguarded horizontal far-field bound $\|K(y, z)\| \le C \|y\|^{-1}$ at
$(y, z) = (0, \pi / 2)$. -/
theorem not_exists_farField_inv_norm_at_zero :
    1 ≤ Real.sqrt (‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + (Real.pi / 2) ^ 2) ∧
      |Real.pi / 2| ≤ Real.pi ∧
      ¬ ∃ C : ℝ,
        ‖cyl3BiotSavartKernel 0 (Real.pi / 2)‖ ≤ C * ‖(0 : EuclideanSpace ℝ (Fin 2))‖⁻¹ := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  refine ⟨by rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity)]; linarith,
    by rw [abs_of_pos (by positivity)]; linarith, ?_⟩
  rintro ⟨C, hC⟩
  simp only [norm_zero, inv_zero, mul_zero] at hC
  linarith [norm_pos_iff.mpr cyl3BiotSavartKernel_zero_pi_div_two_ne_zero]

/-- Nonzero far-field witness at $(e_0, 0)$ with $y \neq 0$, whereas the vertical component
vanishes by oddness in $k$. -/
theorem cyl3BiotSavartKernel_single_zero_ne_zero :
    cyl3BiotSavartKernel (EuclideanSpace.single 0 1) 0 ≠ 0 ∧
      cyl3BiotSavartKernel (EuclideanSpace.single 0 1) 0 2 = 0 := by
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_ne : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrArg (fun v ↦ v 0) h
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_0 : e0 0 = 1 := by simp [e0]
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · have hc0 : cyl3BiotSavartKernel e0 0 0 = 0 := by simp [hzero]
    rw [cyl3BiotSavartKernel_apply (Or.inl he0_ne) 0] at hc0
    have hsum0 : Summable (fun k : ℤ ↦ biotSavart3DTerm e0 0 k 0) :=
      (EuclideanSpace.proj (0 : Fin 3)).summable (summable_biotSavart3DTerm (Or.inl he0_ne))
    have hnn : ∀ k : ℤ, 0 ≤ biotSavart3DTerm e0 0 k 0 := fun k ↦ by
      rw [biotSavart3DTerm_apply_zero, he0_0]; positivity
    have hpos0 : 0 < biotSavart3DTerm e0 0 0 0 := by
      rw [biotSavart3DTerm_apply_zero, he0_0, he0_norm]; simp [Real.pi_pos]
    linarith [hsum0.tsum_pos hnn 0 hpos0]
  · rw [cyl3BiotSavartKernel_apply (Or.inl he0_ne) 2]
    have hodd : (fun k : ℤ ↦ biotSavart3DTerm e0 0 (-k) 2) =
        fun k : ℤ ↦ -biotSavart3DTerm e0 0 k 2 := funext fun k ↦ by
      simp only [biotSavart3DTerm_apply_two, zero_add]
      rw [show (2 * Real.pi * ((-k : ℤ) : ℝ)) ^ 2 = (2 * Real.pi * (k : ℝ)) ^ 2 by push_cast; ring]
      push_cast; ring
    have heq : ∑' k : ℤ, biotSavart3DTerm e0 0 k 2 = -(∑' k : ℤ, biotSavart3DTerm e0 0 k 2) := by
      calc ∑' k : ℤ, biotSavart3DTerm e0 0 k 2
          = ∑' k : ℤ, biotSavart3DTerm e0 0 (-k) 2 := ((Equiv.neg ℤ).tsum_eq _).symm
        _ = ∑' k : ℤ, -biotSavart3DTerm e0 0 k 2 := by rw [hodd]
        _ = -(∑' k : ℤ, biotSavart3DTerm e0 0 k 2) := tsum_neg
    linarith

private lemma newtonHessian3DTerm_one_one_of_coord_one_zero {u : EuclideanSpace ℝ (Fin 2)}
    (hu_1 : u 1 = 0) (hu_pos : 0 < ‖u‖) (k : ℤ) :
    newtonHessian3DTerm 1 1 u 0 k =
      -(4 * Real.pi)⁻¹ * ((Real.sqrt (‖u‖ ^ 2 + (2 * Real.pi * k) ^ 2)) ^ 3)⁻¹ := by
  set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![u 0, u 1, (0 : ℝ) + 2 * Real.pi * k]
  have hv_norm : ‖v‖ = Real.sqrt (‖u‖ ^ 2 + (2 * Real.pi * k) ^ 2) := by
    simpa [v] using norm_cyl_vec u ((0 : ℝ) + 2 * Real.pi * k)
  have hv_pos : 0 < ‖v‖ := by rw [hv_norm, Real.sqrt_pos]; positivity
  change (4 * Real.pi)⁻¹ * (3 * v 1 * v 1 - (if (1 : Fin 3) = 1 then ‖v‖ ^ 2 else 0)) /
      ‖v‖ ^ 5 = _
  rw [show v 1 = 0 from hu_1]; simp only [mul_zero, zero_sub, ↓reduceIte]
  rw [← hv_norm]; field_simp

/-- Nonzero negative diagonal and vanishing off-diagonal witnesses for `cyl3NewtonHessian` at
$(e_0, 0)$. -/
theorem cyl3NewtonHessian_single_zero_neg :
    cyl3NewtonHessian 1 1 (EuclideanSpace.single 0 1) 0 < 0 ∧
      cyl3NewtonHessian 0 1 (EuclideanSpace.single 0 1) 0 = 0 := by
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_ne : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrArg (fun v ↦ v 0) h
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_1 : e0 1 = 0 := by simp [e0]
  refine ⟨?_, by rw [cyl3NewtonHessian_def]; simp [newtonHessian3DTerm_def, he0_1]⟩
  rw [cyl3NewtonHessian_def, ← neg_pos, ← tsum_neg]
  have hsum := (summable_newtonHessian3DTerm 1 1 (y := e0) (z := 0) (Or.inl he0_ne)).neg
  have hterm_pos : ∀ k : ℤ, 0 < -newtonHessian3DTerm 1 1 e0 0 k := fun k ↦ by
    rw [newtonHessian3DTerm_one_one_of_coord_one_zero he0_1 (by linarith) k, he0_norm, neg_mul,
      neg_neg]
    positivity
  exact hsum.tsum_pos (fun k ↦ (hterm_pos k).le) 0 (hterm_pos 0)

/-- Non-vacuity witness for `abs_cyl3NewtonHessian_sub_le` with nonzero Hessian difference. -/
theorem cyl3NewtonHessian_sub_ne_zero_witness :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ‖e0 - 0‖ ≤ 3 / 2 ∧ 2 ≤ ‖(3 : ℝ) • e0 - 0‖ ∧
      cyl3NewtonHessian 1 1 (e0 - (3 : ℝ) • e0) 0 ≠
        cyl3NewtonHessian 1 1 (0 - (3 : ℝ) • e0) 0 := by
  intro e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_1 : e0 1 = 0 := by simp [e0]
  refine ⟨by rw [sub_zero, he0_norm]; norm_num,
    by rw [sub_zero, norm_smul, Real.norm_eq_abs, he0_norm]; norm_num, fun heq ↦ ?_⟩
  set u1 : EuclideanSpace ℝ (Fin 2) := e0 - (3 : ℝ) • e0
  set u0 : EuclideanSpace ℝ (Fin 2) := 0 - (3 : ℝ) • e0
  have hu1_norm : ‖u1‖ = 2 := by
    rw [show u1 = (-2 : ℝ) • e0 by ext m; (fin_cases m <;> simp [u1, e0]); norm_num,
      norm_smul, Real.norm_eq_abs, he0_norm]; norm_num
  have hu0_norm : ‖u0‖ = 3 := by
    dsimp [u0]; rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, he0_norm]; norm_num
  have hsum1 := summable_newtonHessian3DTerm 1 1 (y := u1) (z := 0)
    (Or.inl (norm_pos_iff.mp (by linarith)))
  have hsum0 := summable_newtonHessian3DTerm 1 1 (y := u0) (z := 0)
    (Or.inl (norm_pos_iff.mp (by linarith)))
  have hdiff_zero : ∑' k : ℤ, (newtonHessian3DTerm 1 1 u0 0 k -
      newtonHessian3DTerm 1 1 u1 0 k) = 0 := by
    rw [hsum0.tsum_sub hsum1, ← cyl3NewtonHessian_def, ← cyl3NewtonHessian_def, heq, sub_self]
  have hterm_pos : ∀ k : ℤ,
      0 < newtonHessian3DTerm 1 1 u0 0 k - newtonHessian3DTerm 1 1 u1 0 k := fun k ↦ by
    rw [newtonHessian3DTerm_one_one_of_coord_one_zero (by simp [u0, he0_1]) (by linarith) k,
      newtonHessian3DTerm_one_one_of_coord_one_zero (by simp [u1, he0_1]) (by linarith) k,
      hu0_norm, hu1_norm]
    have hlt := Real.sqrt_lt_sqrt (by positivity)
      (show 2 ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2 < 3 ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2 by linarith)
    have hinv_lt := inv_strictAnti₀ (by positivity)
      (pow_lt_pow_left₀ hlt (by positivity) (n := 3) (by decide))
    nlinarith [show 0 < (4 * Real.pi)⁻¹ by positivity]
  linarith [(hsum0.sub hsum1).tsum_pos (fun k ↦ (hterm_pos k).le) 0 (hterm_pos 0)]

end Witnesses

end PeriodicCylinder
