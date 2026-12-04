/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods.DampedEisenstein

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.NumberTheory.ModularForms.Bounds

/-!
# Lattice Series Identification, Slash Equivariance, and Fundamental-Domain Bounds

Under standard Lean axioms, this submodule identifies `dampedEisenstein` with the unregularized
lattice series `dampedLat` on $\mathrm{Re}(s) > 1$ for balanced finite weights, proves weight-$j$
$\mathrm{SL}_2(\mathbb{Z})$-slash equivariance of `dampedLat`, and establishes uniform polynomial
growth on `ModularGroup.fd` and continuity on $\mathbb{H}$ for `dampedEisenstein` across all
$s \in \mathrm{dampedDom}$ (`\label{sec:esk-lattice-bounds}`).
-/

public noncomputable section

open Complex CongruenceSubgroup Filter HeckeRing.GL2
open Matrix Matrix.SpecialLinearGroup ModularForm Set
open UpperHalfPlane hiding I
open scoped ComplexConjugate MatrixGroups ModularForm Pointwise Real Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods

/-- Right $\mathrm{SL}_2(\mathbb{Z})$-translated finite weight function
`a ↦ W (a ᵥ* γ⁻¹ mod M)`. -/
@[expose] def shiftedWeight {M : ℕ} (W : (Fin 2 → ZMod M) → ℂ) (γ : SL(2, ℤ)) :
    (Fin 2 → ZMod M) → ℂ :=
  fun a ↦ W (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod M)) : Matrix (Fin 2) (Fin 2) (ZMod M)))

/-- Explicit formula for `shiftedWeight`. -/
theorem shiftedWeight_def {M : ℕ} (W : (Fin 2 → ZMod M) → ℂ) (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod M) :
    shiftedWeight W γ a =
      W (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod M)) : Matrix (Fin 2) (Fin 2) (ZMod M))) :=
  rfl

/-- Invariance of the total finite sum $\sum_a W(a)$ under `shiftedWeight`. -/
theorem sum_shiftedWeight {M : ℕ} [NeZero M] (W : (Fin 2 → ZMod M) → ℂ) (γ : SL(2, ℤ)) :
    ∑ a, shiftedWeight W γ a = ∑ a, W a :=
  Matrix.SpecialLinearGroup.sum_comp_vecMul W ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod M))

/-- Unregularized Hecke-damped lattice series
$\mathrm{Im}(\tau)^s \sum_{v \in \mathbb{Z}^2} W(v) (v_0 \tau + v_1)^{-j} |v_0 \tau + v_1|^{-2s}$
for $\mathrm{Re}(s) > 1$. -/
@[expose] def dampedLat {M : ℕ} (W : (Fin 2 → ZMod M) → ℂ) (j : ℕ) (τ : ℍ) (s : ℂ) : ℂ :=
  (τ.im : ℂ) ^ s *
    ∑' v : Fin 2 → ℤ, W ((↑) ∘ v) * (latPoint τ v) ^ (-(j : ℤ)) * normSqCpow (latPoint τ v) s

/-- Explicit formula for `dampedLat`. -/
theorem dampedLat_def {M : ℕ} (W : (Fin 2 → ZMod M) → ℂ) (j : ℕ) (τ : ℍ) (s : ℂ) :
    dampedLat W j τ s =
      (τ.im : ℂ) ^ s * ∑' v : Fin 2 → ℤ,
        W ((↑) ∘ v) * (latPoint τ v) ^ (-(j : ℤ)) * normSqCpow (latPoint τ v) s :=
  rfl

/-- Absolute summability of `(latPoint τ v) ^ (-m) * normSqCpow (latPoint τ v) s` when
$m + 2 \mathrm{Re}(s) > 2$. -/
theorem summable_norm_latPoint_damped (m : ℕ) (τ : ℍ) {s : ℂ}
    (hs : 2 < (m : ℝ) + 2 * s.re) :
    Summable fun v : Fin 2 → ℤ ↦ ‖(latPoint τ v) ^ (-(m : ℤ)) * normSqCpow (latPoint τ v) s‖ := by
  have hr₀ : 0 < EisensteinSeries.r τ := EisensteinSeries.r_pos τ
  refine ((EisensteinSeries.summable_one_div_norm_rpow hs).mul_left
    ((EisensteinSeries.r τ) ^ (-((m : ℝ) + 2 * s.re)))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv0
  · have h0 : latPoint τ 0 = 0 := by simp [latPoint_zero]
    rw [h0, normSqCpow_zero_left, mul_zero, norm_zero]
    positivity
  · have hω_lo : EisensteinSeries.r τ * ‖v‖ ≤ ‖latPoint τ v‖ :=
      EisensteinSeries.r_mul_max_le τ hv0
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hω_pos : 0 < ‖latPoint τ v‖ := lt_of_lt_of_le (by positivity) hω_lo
    have hω_ne : latPoint τ v ≠ 0 := norm_pos_iff.mp hω_pos
    rw [norm_mul, norm_zpow, norm_normSqCpow hω_ne, ← Real.rpow_intCast, Int.cast_neg,
      Int.cast_natCast, ← Real.rpow_add hω_pos (-(m : ℝ)) (-2 * s.re),
      show -(m : ℝ) + -2 * s.re = -((m : ℝ) + 2 * s.re) by ring]
    have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hr₀ hv_pos) hω_lo
      (by linarith : -((m : ℝ) + 2 * s.re) ≤ 0)
    rw [Real.mul_rpow hr₀.le hv_pos.le] at hle
    exact hle

/-- Absolute summability of the `dampedLat` lattice summand when $j + 2 \mathrm{Re}(s) > 2$. -/
theorem summable_norm_dampedLatTerm {M : ℕ} [NeZero M] (W : (Fin 2 → ZMod M) → ℂ)
    (j : ℕ) (τ : ℍ) {s : ℂ} (hs : 2 < (j : ℝ) + 2 * s.re) :
    Summable fun v : Fin 2 → ℤ ↦
      ‖W ((↑) ∘ v) * (latPoint τ v) ^ (-(j : ℤ)) * normSqCpow (latPoint τ v) s‖ := by
  refine ((summable_norm_latPoint_damped j τ hs).mul_left (∑ b, ‖W b‖)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun v ↦ ?_
  rw [mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun b ↦ ‖W b‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _))
    (norm_nonneg _)

private def blockEquiv (M : ℕ) [NeZero M] : ((Fin 2 → ZMod M) × (Fin 2 → ℤ)) ≃ (Fin 2 → ℤ) where
  toFun p i := ((p.1 i).val : ℤ) - (M : ℤ) * p.2 i
  invFun v := (fun i ↦ (v i : ZMod M), fun i ↦ -(v i / (M : ℤ)))
  left_inv := by
    rintro ⟨a, y⟩
    have hM0 : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    refine Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ ?_)
    dsimp only
    have hlt : (((a i).val : ℤ)) < (M : ℤ) := Nat.cast_lt.mpr (a i).val_lt
    have hdiv0 : (((a i).val : ℤ)) / (M : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hlt
    have hrew : ((a i).val : ℤ) - (M : ℤ) * y i = ((a i).val : ℤ) + (-y i) * (M : ℤ) := by ring
    rw [hrew, Int.add_mul_ediv_right _ _ hM0, hdiv0, zero_add, neg_neg]
  right_inv v := funext fun i ↦ by
    dsimp only
    rw [ZMod.val_intCast]
    linarith [Int.emod_add_mul_ediv (v i) (M : ℤ)]

private theorem summable_shifted_latPoint_inv (u : ℂ) (τ : ℍ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun y : Fin 2 → ℤ ↦ ‖(u - latPoint τ y)⁻¹ * normSqCpow (u - latPoint τ y) s‖ := by
  set r₀ := EisensteinSeries.r τ
  have hr₀ : 0 < r₀ := EisensteinSeries.r_pos τ
  obtain ⟨B, hceil, hB1⟩ : ∃ B : ℕ, 2 * ‖u‖ / r₀ < (B : ℝ) ∧ (1 : ℝ) ≤ (B : ℝ) :=
    ⟨Nat.ceil (2 * ‖u‖ / r₀) + 1, by
      push_cast
      linarith [Nat.le_ceil (2 * ‖u‖ / r₀)],
      by exact_mod_cast Nat.le_add_left 1 _⟩
  rw [← Finset.summable_compl_iff (boxFinset B)]
  have h2 : (2 : ℝ) < 1 + 2 * s.re := by linarith
  have hdom : Summable fun y : {y : Fin 2 → ℤ // y ∉ boxFinset B} ↦
      ((r₀ / 2) ^ (-(1 + 2 * s.re))) * ‖(y : Fin 2 → ℤ)‖ ^ (-(1 + 2 * s.re)) :=
    ((EisensteinSeries.summable_one_div_norm_rpow h2).subtype _).mul_left _
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨y, hy⟩ ↦ ?_
  rw [mem_boxFinset_iff, not_le] at hy
  have hy_pos : 0 < ‖y‖ := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hω_lo : r₀ * ‖y‖ ≤ ‖latPoint τ y‖ := EisensteinSeries.r_mul_max_le τ hy0
  have h2u : 2 * ‖u‖ ≤ ‖latPoint τ y‖ := by
    have hmul : 2 * ‖u‖ < r₀ * (B : ℝ) := (div_lt_iff₀' hr₀).mp hceil
    nlinarith
  have hsub_lo : (r₀ / 2) * ‖y‖ ≤ ‖u - latPoint τ y‖ := by
    have htri := norm_sub_norm_le (latPoint τ y) u
    rw [norm_sub_rev] at htri
    linarith
  have hsub_pos : 0 < ‖u - latPoint τ y‖ := lt_of_lt_of_le (mul_pos (half_pos hr₀) hy_pos) hsub_lo
  have hsub_ne : u - latPoint τ y ≠ 0 := norm_pos_iff.mp hsub_pos
  rw [norm_mul, norm_inv, norm_normSqCpow hsub_ne, ← Real.rpow_neg_one ‖u - latPoint τ y‖,
    ← Real.rpow_add hsub_pos (-1) (-2 * s.re),
    show (-1 : ℝ) + -2 * s.re = -(1 + 2 * s.re) by ring]
  have hle := Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hr₀) hy_pos) hsub_lo
    (by linarith : -(1 + 2 * s.re) ≤ 0)
  rw [Real.mul_rpow (by positivity) hy_pos.le] at hle
  exact hle

private theorem tsum_half_sub_latPoint_eq_zero (b : Fin 2 → ℤ) (τ : ℍ) (s : ℂ) :
    ∑' y : Fin 2 → ℤ,
      ((((b 0 : ℂ) * τ + b 1) / 2 - latPoint τ y)⁻¹ *
        normSqCpow (((b 0 : ℂ) * τ + b 1) / 2 - latPoint τ y) s) = 0 := by
  set u : ℂ := ((b 0 : ℂ) * τ + b 1) / 2
  set f : (Fin 2 → ℤ) → ℂ := fun y ↦ (u - latPoint τ y)⁻¹ * normSqCpow (u - latPoint τ y) s
  have hneg : ∀ y : Fin 2 → ℤ, f (b - y) = -f y := fun y ↦ by
    have hsub : u - latPoint τ (b - y) = -(u - latPoint τ y) := by
      dsimp [u]; simp only [latPoint_def, Pi.sub_apply, Int.cast_sub]
      ring
    dsimp [f]
    rw [hsub, inv_neg, normSqCpow_neg, neg_mul]
  have heq : ∑' y, f y = -(∑' y, f y) := by
    conv_lhs => rw [← (Equiv.subLeft b).tsum_eq]
    simp_rw [Equiv.subLeft_apply, hneg, tsum_neg]
  exact CharZero.eq_neg_self_iff.mp heq

/-- For balanced weights $\sum_a W(a) = 0$ and $\mathrm{Re}(s) > 1$, `dampedEisenstein` agrees
with the unregularized lattice series `dampedLat` across all weights $j \ge 1$. -/
theorem dampedEisenstein_eq_dampedLat {M : ℕ} [NeZero M] (W : (Fin 2 → ZMod M) → ℂ)
    (hW : ∑ a, W a = 0) (j : ℕ) (hj : 1 ≤ j) (τ : ℍ) {s : ℂ} (hs : 1 < s.re) :
    dampedEisenstein W j τ s = dampedLat W j τ s := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hscale : ∀ (m : ℕ) (a : Fin 2 → ZMod M) (y : Fin 2 → ℤ),
      ((M : ℂ) ^ m)⁻¹ * normSqCpow (M : ℂ) s *
        (((((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y) ^ (-(m : ℤ))) *
          normSqCpow (((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y) s) =
        (latPoint τ (blockEquiv M (a, y))) ^ (-(m : ℤ)) *
          normSqCpow (latPoint τ (blockEquiv M (a, y))) s := fun m a y ↦ by
    set w : ℂ := ((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y
    have hmul : (M : ℂ) * w = latPoint τ (blockEquiv M (a, y)) := by
      dsimp [w, blockEquiv]; simp only [latPoint_def]
      field_simp [hM0]
      push_cast
      ring
    calc ((M : ℂ) ^ m)⁻¹ * normSqCpow (M : ℂ) s * (w ^ (-(m : ℤ)) * normSqCpow w s)
        = (((M : ℂ) ^ m)⁻¹ * w ^ (-(m : ℤ))) * (normSqCpow (M : ℂ) s * normSqCpow w s) := by ring
      _ = ((M : ℂ) * w) ^ (-(m : ℤ)) * normSqCpow ((M : ℂ) * w) s := by
          rw [← normSqCpow_mul, _root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast,
            mul_pow, mul_inv]
      _ = _ := by rw [hmul]
  have hmod : ∀ (a : Fin 2 → ZMod M) (y : Fin 2 → ℤ),
      (((↑) : ℤ → ZMod M) ∘ blockEquiv M (a, y)) = a := fun a y ↦ by
    ext i
    simp [blockEquiv]
  match j, hj with
  | 1, _ =>
    have hZ_split : ∀ u : ℂ, dampedZeta u τ s =
        (∑' y : Fin 2 → ℤ, (u - latPoint τ y)⁻¹ * normSqCpow (u - latPoint τ y) s) +
          u * ((1 + s) *
            ∑' y : Fin 2 → ℤ, (latPoint τ y) ^ (-2 : ℤ) * normSqCpow (latPoint τ y) s) +
          conj u * (s * ∑' y : Fin 2 → ℤ,
            ((latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹) *
              normSqCpow (latPoint τ y) s) := fun u ↦ by
      have hs1 := (summable_shifted_latPoint_inv u τ hs).of_norm
      have hs2 : Summable fun y : Fin 2 → ℤ ↦
          (latPoint τ y)⁻¹ * normSqCpow (latPoint τ y) s := by
        refine Summable.of_norm ?_
        simpa only [Nat.cast_one, _root_.zpow_neg, zpow_one] using
          summable_norm_latPoint_damped 1 τ (by linarith)
      have hs3a : Summable fun y : Fin 2 → ℤ ↦
          (latPoint τ y) ^ (-2 : ℤ) * normSqCpow (latPoint τ y) s := by
        simpa only [Nat.cast_ofNat] using (summable_norm_latPoint_damped 2 τ (by linarith)).of_norm
      have hs3b : Summable fun y : Fin 2 → ℤ ↦
          ((latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹) * normSqCpow (latPoint τ y) s := by
        refine Summable.of_norm ((summable_norm_latPoint_damped 2 τ (by linarith)).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun y ↦ ?_)
        rw [norm_mul, norm_mul, norm_inv, norm_inv, RCLike.norm_conj, ← mul_inv, ← sq,
          norm_mul, Nat.cast_ofNat, _root_.zpow_neg, zpow_ofNat, norm_inv, norm_pow]
      have hs_lin : Summable fun y : Fin 2 → ℤ ↦
          ((1 + s) * u * (latPoint τ y) ^ (-2 : ℤ) +
            s * conj u * (latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹) *
            normSqCpow (latPoint τ y) s := by
        convert (hs3a.mul_left ((1 + s) * u)).add (hs3b.mul_left (s * conj u)) using 1
        ext y
        ring
      have h0_sum : ∑' y : Fin 2 → ℤ, (latPoint τ y)⁻¹ * normSqCpow (latPoint τ y) s = 0 := by
        have h := tsum_half_sub_latPoint_eq_zero 0 τ s
        simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero, zero_div, zero_sub, inv_neg,
          normSqCpow_neg, neg_mul, tsum_neg, neg_eq_zero] at h
        exact h
      rw [dampedZeta_def]
      have hadd1 : ∑' y, dampedZetaTerm u τ y s =
          (∑' y, ((u - latPoint τ y)⁻¹ * normSqCpow (u - latPoint τ y) s +
            (latPoint τ y)⁻¹ * normSqCpow (latPoint τ y) s)) +
            ∑' y, (((1 + s) * u * (latPoint τ y) ^ (-2 : ℤ) +
              s * conj u * (latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹) *
                normSqCpow (latPoint τ y) s) :=
        (hs1.add hs2).tsum_add hs_lin
      rw [hadd1, hs1.tsum_add hs2, h0_sum, add_zero, add_assoc]
      congr 1
      have hlin_eq : (fun y : Fin 2 → ℤ ↦
          ((1 + s) * u * (latPoint τ y) ^ (-2 : ℤ) +
            s * conj u * (latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹) *
              normSqCpow (latPoint τ y) s) =
          fun y ↦ ((1 + s) * u) * ((latPoint τ y) ^ (-2 : ℤ) * normSqCpow (latPoint τ y) s) +
            (s * conj u) * (((latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹) *
              normSqCpow (latPoint τ y) s) := funext fun y ↦ by ring
      rw [hlin_eq, (hs3a.mul_left _).tsum_add (hs3b.mul_left _), tsum_mul_left, tsum_mul_left]
      ring
    have hhalf1 : ∑' y : Fin 2 → ℤ,
        ((τ : ℂ) / 2 - latPoint τ y)⁻¹ * normSqCpow ((τ : ℂ) / 2 - latPoint τ y) s = 0 := by
      simpa using tsum_half_sub_latPoint_eq_zero ![1, 0] τ s
    have hhalf2 : ∑' y : Fin 2 → ℤ,
        ((1 : ℂ) / 2 - latPoint τ y)⁻¹ * normSqCpow ((1 : ℂ) / 2 - latPoint τ y) s = 0 := by
      simpa using tsum_half_sub_latPoint_eq_zero ![0, 1] τ s
    have hsum_lat := (summable_norm_dampedLatTerm W 1 τ (by linarith)).of_norm
    have hsum_prod := (blockEquiv M).summable_iff.mpr hsum_lat
    rw [dampedEisenstein_one, dampedLat_def, mul_assoc ((τ.im : ℂ) ^ s), mul_assoc ((τ.im : ℂ) ^ s)]
    congr 1
    rw [← (blockEquiv M).tsum_eq]
    change _ = ∑' p : (Fin 2 → ZMod M) × (Fin 2 → ℤ),
      ((fun v : Fin 2 → ℤ ↦ W ((↑) ∘ v) * (latPoint τ v) ^ (-(1 : ℕ) : ℤ) *
        normSqCpow (latPoint τ v) s) ∘ blockEquiv M) p
    rw [hsum_prod.tsum_prod' (fun b ↦ hsum_prod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2),
      tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hZ_split (((a 0).val * (τ : ℂ) + (a 1).val) / M), hZ_split ((τ : ℂ) / 2),
      hZ_split ((1 : ℂ) / 2), hhalf1, hhalf2]
    have hcancel : ∀ C₁ C₂ : ℂ,
        (((∑' y : Fin 2 → ℤ,
            ((((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y)⁻¹ *
              normSqCpow (((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y) s)) +
            (((a 0).val * (τ : ℂ) + (a 1).val) / M) * C₁ +
            conj (((a 0).val * (τ : ℂ) + (a 1).val) / M) * C₂) -
          2 * (a 0).val / M * (0 + ((τ : ℂ) / 2) * C₁ + conj ((τ : ℂ) / 2) * C₂) -
          2 * (a 1).val / M * (0 + ((1 : ℂ) / 2) * C₁ + conj ((1 : ℂ) / 2) * C₂)) =
        ∑' y : Fin 2 → ℤ,
          ((((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y)⁻¹ *
            normSqCpow (((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y) s) := fun C₁ C₂ ↦ by
      simp only [map_div₀, map_add, map_mul, map_natCast, map_ofNat, map_one]
      field_simp [hM0]
      ring
    rw [hcancel]
    have hpull : (M : ℂ)⁻¹ * normSqCpow (M : ℂ) s *
        (W a * ∑' y : Fin 2 → ℤ,
          ((((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y)⁻¹ *
            normSqCpow (((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y) s)) =
        ∑' y : Fin 2 → ℤ, W a *
          (((M : ℂ) ^ 1)⁻¹ * normSqCpow (M : ℂ) s *
            (((((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y) ^ (-(1 : ℕ) : ℤ)) *
              normSqCpow (((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y) s)) := by
      rw [pow_one, ← mul_assoc, mul_comm (_ * _) (W a), mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun y ↦ ?_
      rw [Nat.cast_one, _root_.zpow_neg, zpow_one]
    rw [hpull]
    refine tsum_congr fun y ↦ ?_
    rw [Function.comp_apply, hscale 1 a y, hmod a y, mul_assoc]
  | 2, _ =>
    have hsum_lat := (summable_norm_dampedLatTerm W 2 τ (by linarith)).of_norm
    have hsum_prod := (blockEquiv M).summable_iff.mpr hsum_lat
    have hs_lat2 : Summable fun y : Fin 2 → ℤ ↦
        (latPoint τ y) ^ (-2 : ℤ) * normSqCpow (latPoint τ y) s := by
      simpa only [Nat.cast_ofNat] using (summable_norm_latPoint_damped 2 τ (by linarith)).of_norm
    rw [dampedEisenstein_two, dampedLat_def, mul_assoc ((τ.im : ℂ) ^ s), mul_assoc ((τ.im : ℂ) ^ s)]
    congr 1
    have hP_split : ∀ a : Fin 2 → ZMod M,
        dampedP (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s =
          (∑' y : Fin 2 → ℤ,
            ((((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y) ^ (-2 : ℤ)) *
              normSqCpow (((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y) s) -
          ∑' y : Fin 2 → ℤ, (latPoint τ y) ^ (-2 : ℤ) * normSqCpow (latPoint τ y) s := fun a ↦ by
      have hs_u : Summable fun y : Fin 2 → ℤ ↦
          ((((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y) ^ (-2 : ℤ)) *
            normSqCpow (((a 0).val * (τ : ℂ) + (a 1).val) / M - latPoint τ y) s := by
        have hinj : Function.Injective (fun y : Fin 2 → ℤ ↦ blockEquiv M (a, y)) :=
          fun y₁ y₂ h ↦ (Prod.mk.inj ((blockEquiv M).injective h)).2
        have hs_comp := hs_lat2.comp_injective hinj
        have hns_ne : normSqCpow (M : ℂ) s ≠ 0 := by
          rw [normSqCpow_def, ite_eq_right hM0]
          exact Complex.exp_ne_zero _
        have hc_ne : ((M : ℂ) ^ 2)⁻¹ * normSqCpow (M : ℂ) s ≠ 0 :=
          mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hM0)) hns_ne
        refine (hs_comp.mul_left (((M : ℂ) ^ 2)⁻¹ * normSqCpow (M : ℂ) s)⁻¹).congr fun y ↦ ?_
        dsimp only [Function.comp_apply]
        have hs2_eq := hscale 2 a y
        simp only [Nat.cast_ofNat] at hs2_eq
        rw [← hs2_eq, inv_mul_cancel_left₀ hc_ne]
      rw [dampedP_def]; exact hs_u.tsum_sub hs_lat2
    simp_rw [hP_split, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW, zero_mul, sub_zero]
    rw [← (blockEquiv M).tsum_eq]
    change _ = ∑' p : (Fin 2 → ZMod M) × (Fin 2 → ℤ),
      ((fun v : Fin 2 → ℤ ↦ W ((↑) ∘ v) * (latPoint τ v) ^ (-(2 : ℕ) : ℤ) *
        normSqCpow (latPoint τ v) s) ∘ blockEquiv M) p
    rw [hsum_prod.tsum_prod' (fun b ↦ hsum_prod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2),
      tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, mul_comm (_ * _) (W a), mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    have hs2_eq := hscale 2 a y
    simp only [Nat.cast_ofNat] at hs2_eq ⊢
    rw [Function.comp_apply, hs2_eq, hmod a y, mul_assoc]
  | m + 3, _ => rw [dampedEisenstein_add_three, dampedLat_def]

/-- Weight-$j$ $\mathrm{SL}_2(\mathbb{Z})$-slash equivariance of `dampedLat`. -/
theorem dampedLat_slash_apply {M : ℕ} (W : (Fin 2 → ZMod M) → ℂ) (j : ℕ) (s : ℂ)
    (γ : SL(2, ℤ)) :
    (fun τ ↦ dampedLat W j τ s) ∣[(j : ℤ)] γ = fun τ ↦ dampedLat (shiftedWeight W γ) j τ s := by
  ext τ
  set D := UpperHalfPlane.denom γ τ
  have hD : D ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hns_pos : 0 < Complex.normSq D := Complex.normSq_pos.mpr hD
  have him : (((γ • τ).im : ℝ) : ℂ) ^ s = (τ.im : ℂ) ^ s * normSqCpow D s := by
    rw [ModularGroup.im_smul_eq_div_normSq,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos τ.im_pos hns_pos).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr τ.im_pos.ne'),
      normSqCpow_def, ite_eq_right hD, ← Complex.exp_add,
      ← Complex.ofReal_log (div_pos τ.im_pos hns_pos).le, ← Complex.ofReal_log τ.im_pos.le,
      Real.log_div τ.im_pos.ne' hns_pos.ne']
    congr 1
    push_cast
    ring
  have hlat : ∀ v : Fin 2 → ℤ,
      latPoint (γ • τ) v = latPoint τ (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) / D := fun v ↦
    UpperHalfPlane.intCast_mul_smul_add_intCast γ τ v
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    Matrix.toLinearEquivRight'OfInv
      (M := ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (M' := (γ : Matrix (Fin 2) (Fin 2) ℤ))
      (by simp [Matrix.adjugate_mul]) (by simp [Matrix.mul_adjugate])
  rw [ModularForm.SL_slash_apply, dampedLat_def, dampedLat_def, him]
  have hpull : (τ.im : ℂ) ^ s * normSqCpow D s *
      (∑' v : Fin 2 → ℤ, W ((↑) ∘ v) * (latPoint (γ • τ) v) ^ (-(j : ℤ)) *
        normSqCpow (latPoint (γ • τ) v) s) * D ^ (-(j : ℤ)) =
      (τ.im : ℂ) ^ s * ∑' v : Fin 2 → ℤ,
        W ((↑) ∘ v) * ((latPoint (γ • τ) v) ^ (-(j : ℤ)) * D ^ (-(j : ℤ))) *
          (normSqCpow (latPoint (γ • τ) v) s * normSqCpow D s) := by
    rw [mul_assoc ((τ.im : ℂ) ^ s), mul_assoc ((τ.im : ℂ) ^ s), ← tsum_mul_left, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun v ↦ ?_
    ring
  rw [hpull]
  congr 1
  rw [← e.symm.toEquiv.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  simp only [LinearEquiv.coe_toEquiv]
  have hev : (e.symm v) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = v := e.apply_symm_apply v
  have hW_eq : W ((↑) ∘ e.symm v) = shiftedWeight W γ ((↑) ∘ v) := by
    have hsymm : e.symm v = v ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := rfl
    rw [hsymm, TauCeti.EisensteinSeries.intCast_comp_vecMul]
    rfl
  rw [hW_eq, hlat (e.symm v), hev, div_zpow, div_mul_cancel₀ _ (zpow_ne_zero _ hD),
    ← normSqCpow_mul, div_mul_cancel₀ _ hD]

private theorem fd_latPoint_bounds {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    (1 / 2 : ℝ) ≤ τ.im ∧ ‖(τ : ℂ)‖ ≤ 2 * τ.im ∧
      ∀ v : Fin 2 → ℤ, (1 / 2 : ℝ) * ‖v‖ ≤ ‖latPoint τ v‖ := by
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have him_lo : (1 / 2 : ℝ) ≤ τ.im := by nlinarith [τ.im_pos]
  have hnorm_τ : ‖(τ : ℂ)‖ ≤ 2 * τ.im := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (τ : ℂ)
    rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, abs_of_pos τ.im_pos] at h1
    linarith [hτ.2]
  refine ⟨him_lo, hnorm_τ, fun v ↦ ?_⟩
  set c : ℝ := (v 0 : ℝ)
  set d : ℝ := (v 1 : ℝ)
  set m : ℝ := max |c| |d|
  have hv_le : ‖v‖ ≤ m := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [Int.norm_eq_abs]
      exact le_max_left |c| |d|
    · rw [Int.norm_eq_abs]
      exact le_max_right |c| |d|
  have hns : Complex.normSq (latPoint τ v) =
      c ^ 2 * Complex.normSq (τ : ℂ) + 2 * c * d * τ.re + d ^ 2 := by
    simp only [latPoint_def, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, Complex.add_im, Complex.mul_im, add_zero, c, d]
    ring
  have hc_ge : c ^ 2 ≤ c ^ 2 * Complex.normSq (τ : ℂ) :=
    le_mul_of_one_le_right (sq_nonneg c) hτ.1
  have hcd_ge : -(|c| * |d|) ≤ 2 * c * d * τ.re := by
    have habs : |2 * c * d * τ.re| ≤ |c| * |d| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hτ.2, mul_nonneg (abs_nonneg c) (abs_nonneg d)]
    linarith [neg_abs_le (2 * c * d * τ.re)]
  have hquad : (1 / 4 : ℝ) * m ^ 2 ≤ |c| ^ 2 - |c| * |d| + |d| ^ 2 := by
    dsimp only [m]
    rcases max_choice |c| |d| with hm | hm
    · rw [hm]
      nlinarith [sq_nonneg (|c| / 2 - |d|)]
    · rw [hm]
      nlinarith [sq_nonneg (|d| / 2 - |c|)]
  have hsq_lo : ((1 / 2 : ℝ) * ‖v‖) ^ 2 ≤ ‖latPoint τ v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hns]
    have hvm : ‖v‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_le 2
    have hcsq : |c| ^ 2 = c ^ 2 := sq_abs c
    have hdsq : |d| ^ 2 = d ^ 2 := sq_abs d
    linarith
  nlinarith [norm_nonneg (latPoint τ v), norm_nonneg v]

private theorem norm_zpow_mul_normSqCpow_le_of_ge {w s : ℂ} {r₀ R : ℝ} (m : ℕ) (hm : 1 ≤ m)
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hs : s ∈ dampedDom) (hsR : ‖s‖ ≤ R)
    (hw : w = 0 ∨ r₀ ≤ ‖w‖) :
    ‖w ^ (-(m : ℤ)) * normSqCpow w s‖ ≤ r₀ ^ (-(m : ℝ) - 2 * R) := by
  rcases eq_or_ne w 0 with rfl | hw_ne
  · rw [normSqCpow_zero_left, mul_zero, norm_zero]
    positivity
  · have hge : r₀ ≤ ‖w‖ := hw.resolve_left hw_ne
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hr₀ hge
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hs_lo : -1 / 5 < s.re := hs
    have hs_hi : s.re ≤ R := (le_abs_self s.re).trans ((Complex.abs_re_le_norm s).trans hsR)
    rw [norm_mul, norm_zpow, norm_normSqCpow hw_ne, ← Real.rpow_intCast, Int.cast_neg,
      Int.cast_natCast, ← Real.rpow_add hw_pos (-(m : ℝ)) (-2 * s.re)]
    exact (Real.rpow_le_rpow_of_nonpos hr₀ hge (by linarith : -(m : ℝ) + -2 * s.re ≤ 0)).trans
      (Real.rpow_le_rpow_of_exponent_ge hr₀ hr₀1 (by linarith))

private theorem divPoint_sub_latPoint_dichotomy {K : ℕ} (hK : 0 < K) (b : Fin 2 → ℤ)
    (_hb : ∀ i, 0 ≤ b i ∧ b i < (K : ℤ)) (y : Fin 2 → ℤ) :
    (∀ τ : ℍ, ((b 0 : ℂ) * τ + b 1) / K - latPoint τ y = 0) ∨
      (∀ τ : ℍ, ((b 0 : ℂ) * τ + b 1) / K - latPoint τ y ≠ 0 ∧
        (τ ∈ ModularGroup.fd →
          1 / (2 * (K : ℝ)) ≤ ‖((b 0 : ℂ) * τ + b 1) / K - latPoint τ y‖)) := by
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  set w : Fin 2 → ℤ := fun i ↦ b i - (K : ℤ) * y i
  have hmul : ∀ τ : ℍ, (K : ℂ) * (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y) = latPoint τ w :=
    fun τ ↦ by
      dsimp [w]; simp only [latPoint_def]
      field_simp [hK0]
      push_cast
      ring
  rcases eq_or_ne w 0 with hw0 | hw_ne
  · refine Or.inl fun τ ↦ ?_
    have h0 : (K : ℂ) * (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y) = 0 := by
      rw [hmul τ, hw0]
      simp [latPoint_zero]
    exact (mul_eq_zero.mp h0).resolve_left hK0
  · refine Or.inr fun τ ↦ ?_
    have hl_pos : 0 < ‖latPoint τ w‖ :=
      lt_of_lt_of_le (mul_pos (EisensteinSeries.r_pos τ) (norm_pos_iff.mpr hw_ne))
        (EisensteinSeries.r_mul_max_le τ hw_ne)
    have hne : ((b 0 : ℂ) * τ + b 1) / K - latPoint τ y ≠ 0 := fun h0 ↦ by
      have hm := hmul τ
      rw [h0, mul_zero] at hm
      exact hl_pos.ne' (by rw [← hm, norm_zero])
    refine ⟨hne, fun hτ ↦ ?_⟩
    obtain ⟨_, _, hfd_lo⟩ := fd_latPoint_bounds hτ
    obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw_ne
    have hw1 : (1 : ℝ) ≤ ‖w‖ := by
      have hi1 : (1 : ℝ) ≤ ‖w i₀‖ := by
        rw [Int.norm_eq_abs]
        exact_mod_cast Int.one_le_abs hi₀
      exact hi1.trans (norm_le_pi_norm w i₀)
    have hnorm_eq : (K : ℝ) * ‖((b 0 : ℂ) * τ + b 1) / K - latPoint τ y‖ = ‖latPoint τ w‖ := by
      have hm := congrArg norm (hmul τ)
      rwa [norm_mul, Complex.norm_natCast] at hm
    rw [div_le_iff₀' (by positivity)]
    have hlo := hfd_lo w
    nlinarith

private theorem dampedDiv_fd_poly_bound {K : ℕ} (hK : 0 < K) (b : Fin 2 → ℤ)
    (hb : ∀ i, 0 ≤ b i ∧ b i < (K : ℤ)) {s₀ : ℂ} {r : ℝ}
    (hsub : Metric.closedBall s₀ (2 * r) ⊆ dampedDom) :
    ∃ C > 0, ∀ τ ∈ ModularGroup.fd, ∀ s ∈ Metric.closedBall s₀ (2 * r),
      ‖dampedP (((b 0 : ℂ) * τ + b 1) / K) τ s‖ ≤ C * τ.im ^ 3 ∧
      ‖dampedZeta (((b 0 : ℂ) * τ + b 1) / K) τ s‖ ≤ C * τ.im ^ 3 := by
  set R : ℝ := ‖s₀‖ + 2 * |r| + 1
  set r_min : ℝ := 1 / (2 * (K : ℝ))
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hr_min_pos : 0 < r_min := by positivity
  have hr_min_le1 : r_min ≤ 1 := by
    dsimp [r_min]
    rw [div_le_iff₀ (by positivity)]
    linarith
  set S_tail : ℝ := ∑' y : Fin 2 → ℤ, ‖y‖ ^ (-(13 / 5 : ℝ))
  set C_box1 : ℝ := r_min ^ (-1 - 2 * R) + (1 / 2 : ℝ) ^ (-1 - 2 * R) +
    ((1 + R) + R) * 4 * (1 / 2 : ℝ) ^ (-2 - 2 * R)
  set C_box2 : ℝ := r_min ^ (-2 - 2 * R) + (1 / 2 : ℝ) ^ (-2 - 2 * R)
  set C_box : ℝ := 2 * (C_box1 + C_box2)
  set C_t : ℝ := (200 * (1 + R) ^ 2 * Real.exp (2 * R)) * 32 * (2 ^ (3 + 2 * R)) * S_tail
  refine ⟨5000 * C_box + C_t + 1, by positivity, fun τ hτ s hs ↦ ?_⟩
  obtain ⟨him_lo, hnorm_τ, hfd_lo⟩ := fd_latPoint_bounds hτ
  have hs_dom : s ∈ dampedDom := hsub hs
  have hsR : ‖s‖ ≤ R := by
    have hd := hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hd
    have htri := norm_sub_norm_le s s₀
    linarith [le_abs_self r]
  set u : ℂ := ((b 0 : ℂ) * τ + b 1) / K
  have hu_le : ‖u‖ ≤ 4 * τ.im := by
    dsimp [u]
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    have hb0 : ‖(b 0 : ℂ)‖ ≤ K := by
      rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (hb 0).1)]
      exact_mod_cast (hb 0).2.le
    have hb1 : ‖(b 1 : ℂ)‖ ≤ K := by
      rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (hb 1).1)]
      exact_mod_cast (hb 1).2.le
    have htri := norm_add_le ((b 0 : ℂ) * τ) (b 1 : ℂ)
    rw [norm_mul] at htri
    have hm0 : ‖(b 0 : ℂ)‖ * ‖(τ : ℂ)‖ ≤ K * (2 * τ.im) :=
      mul_le_mul hb0 hnorm_τ (norm_nonneg _) (by positivity)
    nlinarith
  obtain ⟨B, hB_lo, hB_hi, _⟩ :
      ∃ B : ℕ, 16 * τ.im < (B : ℝ) ∧ (B : ℝ) ≤ 16 * τ.im + 2 ∧ (1 : ℝ) ≤ (B : ℝ) :=
    ⟨Nat.ceil (16 * τ.im) + 1, by
      push_cast
      linarith [Nat.le_ceil (16 * τ.im)],
      by
        push_cast
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * τ.im)],
      by exact_mod_cast Nat.le_add_left 1 _⟩
  have hcard : ((boxFinset B).card : ℝ) ≤ 5000 * τ.im ^ 2 := by
    rw [card_boxFinset]
    push_cast
    nlinarith [τ.im_pos]
  have hlat_dich : ∀ y : Fin 2 → ℤ, latPoint τ y = 0 ∨ (1 / 2 : ℝ) ≤ ‖latPoint τ y‖ := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy0
    · exact Or.inl (by simp [latPoint_zero])
    · refine Or.inr ?_
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy0
      have hy1 : (1 : ℝ) ≤ ‖y‖ := by
        have hi1 : (1 : ℝ) ≤ ‖y i₀‖ := by
          rw [Int.norm_eq_abs]
          exact_mod_cast Int.one_le_abs hi₀
        exact hi1.trans (norm_le_pi_norm y i₀)
      linarith [hfd_lo y]
  have hu_dich : ∀ y : Fin 2 → ℤ, u - latPoint τ y = 0 ∨ r_min ≤ ‖u - latPoint τ y‖ := fun y ↦ by
    rcases divPoint_sub_latPoint_dichotomy hK b hb y with h0 | h1
    · exact Or.inl (h0 τ)
    · exact Or.inr ((h1 τ).2 hτ)
  have hP_term_box : ∀ y : Fin 2 → ℤ, ‖dampedPTerm u τ y s‖ ≤ C_box * τ.im := fun y ↦ by
    have h1 := norm_zpow_mul_normSqCpow_le_of_ge 2 (by omega) hr_min_pos hr_min_le1 hs_dom hsR
      (hu_dich y)
    have h2 := norm_zpow_mul_normSqCpow_le_of_ge 2 (by omega) (by norm_num) (by norm_num)
      hs_dom hsR (hlat_dich y)
    simp only [Nat.cast_ofNat] at h1 h2
    have hbd : ‖dampedPTerm u τ y s‖ ≤ C_box2 := by
      rw [dampedPTerm_def]; dsimp [C_box2]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hC1 : 0 ≤ C_box1 := by positivity
    have hC2 : 0 ≤ C_box2 := by positivity
    dsimp [C_box]
    nlinarith [him_lo]
  have hZ_term_box : ∀ y : Fin 2 → ℤ, ‖dampedZetaTerm u τ y s‖ ≤ C_box * τ.im := fun y ↦ by
    have h1 := norm_zpow_mul_normSqCpow_le_of_ge 1 (by omega) hr_min_pos hr_min_le1 hs_dom hsR
      (hu_dich y)
    have h2 := norm_zpow_mul_normSqCpow_le_of_ge 1 (by omega) (by norm_num) (by norm_num)
      hs_dom hsR (hlat_dich y)
    have h3 := norm_zpow_mul_normSqCpow_le_of_ge 2 (by omega) (by norm_num) (by norm_num)
      hs_dom hsR (hlat_dich y)
    simp only [Nat.cast_one, _root_.zpow_neg, zpow_one] at h1 h2
    simp only [Nat.cast_ofNat] at h3
    have h3' : ‖(latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹ * normSqCpow (latPoint τ y) s‖ ≤
        (1 / 2 : ℝ) ^ (-2 - 2 * R) := by
      have hn : ‖(latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹ * normSqCpow (latPoint τ y) s‖ =
          ‖(latPoint τ y) ^ (-2 : ℤ) * normSqCpow (latPoint τ y) s‖ := by
        rw [norm_mul, norm_mul, norm_inv, norm_inv, RCLike.norm_conj, ← mul_inv, ← sq,
          norm_mul, _root_.zpow_neg, zpow_ofNat, norm_inv, norm_pow]
      rwa [hn]
    have hlin_norm : ‖((1 + s) * u * (latPoint τ y) ^ (-2 : ℤ) +
        s * conj u * (latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹) *
          normSqCpow (latPoint τ y) s‖ ≤
        ((1 + R) + R) * 4 * (1 / 2 : ℝ) ^ (-2 - 2 * R) * τ.im := by
      rw [add_mul]
      refine (norm_add_le _ _).trans ?_
      have ha : ‖(1 + s) * u * (latPoint τ y) ^ (-2 : ℤ) * normSqCpow (latPoint τ y) s‖ ≤
          (1 + R) * (4 * τ.im) * (1 / 2 : ℝ) ^ (-2 - 2 * R) := by
        rw [mul_assoc ((1 + s) * u), norm_mul, norm_mul]
        have h1s : ‖1 + s‖ ≤ 1 + R := (norm_add_le 1 s).trans (by simp [hsR])
        exact mul_le_mul (mul_le_mul h1s hu_le (norm_nonneg _) (by positivity)) h3
          (norm_nonneg _) (by positivity)
      have hb' : ‖s * conj u * (latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹ *
          normSqCpow (latPoint τ y) s‖ ≤ R * (4 * τ.im) * (1 / 2 : ℝ) ^ (-2 - 2 * R) := by
        have hrew : s * conj u * (latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹ *
            normSqCpow (latPoint τ y) s =
            (s * conj u) * ((latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹ *
              normSqCpow (latPoint τ y) s) := by ring
        rw [hrew, norm_mul, norm_mul, RCLike.norm_conj]
        exact mul_le_mul (mul_le_mul hsR hu_le (norm_nonneg _) (by positivity)) h3'
          (norm_nonneg _) (by positivity)
      linarith
    rw [dampedZetaTerm_def]
    have hsum12 : ‖(u - latPoint τ y)⁻¹ * normSqCpow (u - latPoint τ y) s +
        (latPoint τ y)⁻¹ * normSqCpow (latPoint τ y) s‖ ≤
        (r_min ^ (-1 - 2 * R) + (1 / 2 : ℝ) ^ (-1 - 2 * R)) * (2 * τ.im) := by
      have ht := (norm_add_le _ _).trans (add_le_add h1 h2)
      have hpos_r : 0 ≤ r_min ^ (-1 - 2 * R) + (1 / 2 : ℝ) ^ (-1 - 2 * R) := by positivity
      nlinarith [him_lo, hpos_r]
    have htot := (norm_add_le _ _).trans (add_le_add hsum12 hlin_norm)
    have hC2 : 0 ≤ C_box2 := by positivity
    have hlin_nn : 0 ≤ ((1 + R) + R) * 4 * (1 / 2 : ℝ) ^ (-2 - 2 * R) := by positivity
    dsimp [C_box, C_box1]
    nlinarith [him_lo]
  have htail_common : ∀ y : Fin 2 → ℤ, y ∉ boxFinset B →
      2 * ‖u‖ ≤ ‖latPoint τ y‖ ∧ y ≠ 0 ∧ (1 : ℝ) ≤ ‖y‖ ∧
        ‖latPoint τ y‖ ^ (-3 - 2 * s.re) ≤
          (2 ^ (3 + 2 * R)) * ‖y‖ ^ (-(13 / 5 : ℝ)) := fun y hy ↦ by
    rw [mem_boxFinset_iff, not_le] at hy
    have hy1 : (1 : ℝ) ≤ ‖y‖ := by linarith
    have hy_pos : 0 < ‖y‖ := by linarith
    have hy0 : y ≠ 0 := norm_pos_iff.mp hy_pos
    have h2u : 2 * ‖u‖ ≤ ‖latPoint τ y‖ := by linarith [hfd_lo y]
    have hexp_lo : -3 - 2 * R ≤ -3 - 2 * s.re := by
      have hs_hi : s.re ≤ R := (le_abs_self s.re).trans ((Complex.abs_re_le_norm s).trans hsR)
      linarith
    have hexp_hi : -3 - 2 * s.re ≤ -(13 / 5 : ℝ) := by
      have hs_lo : -1 / 5 < s.re := hs_dom
      linarith
    have hhalf_pos : 0 < (1 / 2 : ℝ) * ‖y‖ := by positivity
    have h1 := Real.rpow_le_rpow_of_nonpos hhalf_pos (hfd_lo y)
      (by linarith : -3 - 2 * s.re ≤ 0)
    rw [Real.mul_rpow (by norm_num) (norm_nonneg y)] at h1
    have h2 : (1 / 2 : ℝ) ^ (-3 - 2 * s.re) ≤ 2 ^ (3 + 2 * R) := by
      have heq : (2 : ℝ) ^ (3 + 2 * R) = (1 / 2 : ℝ) ^ (-3 - 2 * R) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1
        ring
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_lo
    have h3 : ‖y‖ ^ (-3 - 2 * s.re) ≤ ‖y‖ ^ (-(13 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hy1 hexp_hi
    exact ⟨h2u, hy0, hy1, h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))⟩
  have hS_sum : Summable fun y : Fin 2 → ℤ ↦ ‖y‖ ^ (-(13 / 5 : ℝ)) :=
    EisensteinSeries.summable_one_div_norm_rpow (by linarith : (2 : ℝ) < 13 / 5)
  have hP_tail : ∀ y : Fin 2 → ℤ, y ∉ boxFinset B →
      ‖dampedPTerm u τ y s‖ ≤
        ((200 * (1 + R) ^ 2 * Real.exp (2 * R)) * 32 * (2 ^ (3 + 2 * R)) * τ.im ^ 3) *
          ‖y‖ ^ (-(13 / 5 : ℝ)) := fun y hy ↦ by
    obtain ⟨h2u, hy0, _, hpow⟩ := htail_common y hy
    have ht := norm_dampedPTerm_tail hs_dom h2u hy0
    have hC1 : 80 * (1 + ‖s‖) * Real.exp (2 * ‖s‖) ≤ 200 * (1 + R) ^ 2 * Real.exp (2 * R) := by
      have h1s : 1 + ‖s‖ ≤ (1 + R) ^ 2 := by nlinarith [norm_nonneg s]
      have hexp : Real.exp (2 * ‖s‖) ≤ Real.exp (2 * R) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [Real.exp_pos (2 * ‖s‖), Real.exp_pos (2 * R)]
    have hu32 : ‖u‖ ≤ 32 * τ.im ^ 3 := by
      have h4im : (1 : ℝ) ≤ 4 * τ.im ^ 2 := by nlinarith [him_lo]
      calc ‖u‖ ≤ 4 * τ.im * 1 := by linarith
        _ ≤ 4 * τ.im * (4 * τ.im ^ 2) := mul_le_mul_of_nonneg_left h4im (by positivity)
        _ ≤ 32 * τ.im ^ 3 := by nlinarith [pow_pos τ.im_pos 3]
    calc ‖dampedPTerm u τ y s‖
        ≤ (200 * (1 + R) ^ 2 * Real.exp (2 * R)) * (32 * τ.im ^ 3) *
            ((2 ^ (3 + 2 * R)) * ‖y‖ ^ (-(13 / 5 : ℝ))) :=
          ht.trans (mul_le_mul (mul_le_mul hC1 hu32 (norm_nonneg _) (by positivity)) hpow
            (by positivity) (by positivity))
      _ = _ := by ring
  have hZ_tail : ∀ y : Fin 2 → ℤ, y ∉ boxFinset B →
      ‖dampedZetaTerm u τ y s‖ ≤
        ((200 * (1 + R) ^ 2 * Real.exp (2 * R)) * 32 * (2 ^ (3 + 2 * R)) * τ.im ^ 3) *
          ‖y‖ ^ (-(13 / 5 : ℝ)) := fun y hy ↦ by
    obtain ⟨h2u, hy0, _, hpow⟩ := htail_common y hy
    have ht := norm_dampedZetaTerm_tail hs_dom h2u hy0
    have hC1 : 200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖) ≤
        200 * (1 + R) ^ 2 * Real.exp (2 * R) := by gcongr
    have hu32 : ‖u‖ ^ 2 ≤ 32 * τ.im ^ 3 := by
      have hu2 : ‖u‖ ^ 2 ≤ 16 * τ.im ^ 2 := by nlinarith [norm_nonneg u]
      have h2im : (1 : ℝ) ≤ 2 * τ.im := by linarith [him_lo]
      calc ‖u‖ ^ 2 ≤ 16 * τ.im ^ 2 * 1 := by linarith
        _ ≤ 16 * τ.im ^ 2 * (2 * τ.im) := mul_le_mul_of_nonneg_left h2im (by positivity)
        _ = 32 * τ.im ^ 3 := by ring
    calc ‖dampedZetaTerm u τ y s‖
        ≤ (200 * (1 + R) ^ 2 * Real.exp (2 * R)) * (32 * τ.im ^ 3) *
            ((2 ^ (3 + 2 * R)) * ‖y‖ ^ (-(13 / 5 : ℝ))) :=
          ht.trans (mul_le_mul (mul_le_mul hC1 hu32 (sq_nonneg _) (by positivity)) hpow
            (by positivity) (by positivity))
      _ = _ := by ring
  have hsplit_bound : ∀ (term : (Fin 2 → ℤ) → ℂ),
      (∀ y, ‖term y‖ ≤ C_box * τ.im) →
      (∀ y ∉ boxFinset B, ‖term y‖ ≤
        ((200 * (1 + R) ^ 2 * Real.exp (2 * R)) * 32 * (2 ^ (3 + 2 * R)) * τ.im ^ 3) *
          ‖y‖ ^ (-(13 / 5 : ℝ))) →
      ‖∑' y, term y‖ ≤ (5000 * C_box + C_t + 1) * τ.im ^ 3 := by
    intro term hbox htl
    let Sc : Set (Fin 2 → ℤ) := ((boxFinset B : Set (Fin 2 → ℤ)))ᶜ
    have hsum_compl : Summable fun y : Sc ↦ ‖term y‖ :=
      ((hS_sum.subtype (· ∈ Sc)).mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun ⟨y, hy⟩ ↦ htl y (by simpa [Sc] using hy)
    have hsum_all : Summable fun y : Fin 2 → ℤ ↦ ‖term y‖ :=
      (Finset.summable_compl_iff (boxFinset B)).mp hsum_compl
    rw [← hsum_all.of_norm.sum_add_tsum_compl (s := boxFinset B)]
    have hfin : ‖∑ y ∈ boxFinset B, term y‖ ≤ 5000 * C_box * τ.im ^ 3 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ y ∈ boxFinset B, ‖term y‖
          ≤ ∑ _y ∈ boxFinset B, (C_box * τ.im) := Finset.sum_le_sum fun y _ ↦ hbox y
        _ = ((boxFinset B).card : ℝ) * (C_box * τ.im) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5000 * τ.im ^ 2) * (C_box * τ.im) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 5000 * C_box * τ.im ^ 3 := by ring
    have hinf : ‖∑' y : Sc, term y‖ ≤ C_t * τ.im ^ 3 := by
      refine (norm_tsum_le_tsum_norm hsum_compl).trans ?_
      have hle1 := hsum_compl.tsum_le_tsum (fun ⟨y, hy⟩ ↦ htl y (by simpa [Sc] using hy))
        ((hS_sum.subtype (· ∈ Sc)).mul_left _)
      rw [tsum_mul_left] at hle1
      have hsub_tsum : (∑' y : Sc, ‖(y : Fin 2 → ℤ)‖ ^ (-(13 / 5 : ℝ))) ≤ S_tail :=
        show (∑' y : Sc, ‖(y : Fin 2 → ℤ)‖ ^ (-(13 / 5 : ℝ))) ≤
            ∑' y : Fin 2 → ℤ, ‖y‖ ^ (-(13 / 5 : ℝ)) from
          Summable.tsum_subtype_le (f := fun y : Fin 2 → ℤ ↦ ‖y‖ ^ (-(13 / 5 : ℝ))) Sc
            (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hS_sum
      refine hle1.trans ?_
      calc ((200 * (1 + R) ^ 2 * Real.exp (2 * R)) * 32 * (2 ^ (3 + 2 * R)) * τ.im ^ 3) *
            (∑' y : Sc, ‖(y : Fin 2 → ℤ)‖ ^ (-(13 / 5 : ℝ)))
          ≤ ((200 * (1 + R) ^ 2 * Real.exp (2 * R)) * 32 * (2 ^ (3 + 2 * R)) * τ.im ^ 3) *
              S_tail :=
            mul_le_mul_of_nonneg_left hsub_tsum (by positivity)
        _ = C_t * τ.im ^ 3 := by
            dsimp [C_t]
            ring
    refine (norm_add_le _ _).trans ?_
    have hpos3 : 0 < τ.im ^ 3 := by positivity
    change ‖∑ x ∈ boxFinset B, term x‖ + ‖∑' x : Sc, term x‖ ≤ _
    linarith
  exact ⟨hsplit_bound _ hP_term_box hP_tail, hsplit_bound _ hZ_term_box hZ_tail⟩

/-- Uniform polynomial growth bound `‖dampedEisenstein W j τ s‖ ≤ C_E * τ.im ^ d` on
`ModularGroup.fd` across closed balls inside `dampedDom`. -/
theorem dampedEisenstein_fd_poly_bound {M : ℕ} [NeZero M] (W : (Fin 2 → ZMod M) → ℂ)
    (j : ℕ) (hj : 1 ≤ j) {s₀ : ℂ} (hs₀ : s₀ ∈ dampedDom) :
    ∃ r > 0, Metric.closedBall s₀ (2 * r) ⊆ dampedDom ∧
      ∃ C_E > 0, ∃ d : ℕ, ∀ τ ∈ ModularGroup.fd, ∀ s ∈ Metric.closedBall s₀ (2 * r),
        ‖dampedEisenstein W j τ s‖ ≤ C_E * τ.im ^ d := by
  obtain ⟨hr, hsub, hall⟩ := ball_in_dampedDom hs₀
  set r := (s₀.re + 1 / 5) / 4
  set R : ℝ := ‖s₀‖ + 2 * r + 1
  obtain ⟨N_s, hNs_ge⟩ : ∃ N_s : ℕ, R ≤ (N_s : ℝ) :=
    ⟨Nat.ceil R + 1, by
      push_cast
      linarith [Nat.le_ceil R]⟩
  have him_pow : ∀ τ ∈ ModularGroup.fd, ∀ s ∈ Metric.closedBall s₀ (2 * r),
      ‖(τ.im : ℂ) ^ s‖ ≤ 2 ^ (N_s + 1) * τ.im ^ N_s := fun τ hτ s hs ↦ by
    obtain ⟨him_lo, _, _⟩ := fd_latPoint_bounds hτ
    obtain ⟨hs_dom, _, hs_norm⟩ := hall s hs
    rw [Complex.norm_cpow_eq_rpow_re_of_pos τ.im_pos]
    have h2im : (1 : ℝ) ≤ 2 * τ.im := by linarith
    have hs_lo : -1 ≤ s.re := by
      linarith
    have hs_hi : s.re ≤ (N_s : ℝ) := by
      linarith [le_abs_self s.re, Complex.abs_re_le_norm s]
    have hrew : τ.im = (2 * τ.im) * (1 / 2 : ℝ) := by ring
    calc τ.im ^ s.re = ((2 * τ.im) * (1 / 2 : ℝ)) ^ s.re := by rw [← hrew]
      _ = (2 * τ.im) ^ s.re * (1 / 2 : ℝ) ^ s.re :=
          Real.mul_rpow (by positivity) (by norm_num)
      _ ≤ (2 * τ.im) ^ (N_s : ℝ) * (1 / 2 : ℝ) ^ (-1 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2im hs_hi)
            (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs_lo)
            (by positivity) (by positivity)
      _ = 2 ^ (N_s + 1) * τ.im ^ N_s := by
          rw [Real.rpow_natCast, one_div, Real.inv_rpow (by norm_num),
            Real.rpow_neg_one, inv_inv, mul_pow, pow_succ]
          ring
  have hM_pos : 0 < M := NeZero.pos M
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hM_ns : ∀ s ∈ Metric.closedBall s₀ (2 * r),
      ‖normSqCpow (M : ℂ) s‖ ≤ (M : ℝ) ^ 2 := fun s hs ↦ by
    obtain ⟨hs_dom, _, _⟩ := hall s hs
    rw [norm_normSqCpow hM0, Complex.norm_natCast]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
    have hexp : -2 * s.re ≤ 2 := by
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hM1 hexp).trans_eq (Real.rpow_ofNat _ 2)
  refine ⟨r, hr, hsub, ?_⟩
  match j, hj with
  | 1, _ =>
    have hb_lift : ∀ (a : Fin 2 → ZMod M) (i : Fin 2),
        0 ≤ ((a i).val : ℤ) ∧ ((a i).val : ℤ) < (M : ℤ) := fun a i ↦
      ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (a i).val_lt⟩
    choose Ca hCa_pos hCa using fun a : Fin 2 → ZMod M ↦
      dampedDiv_fd_poly_bound hM_pos (fun i ↦ ((a i).val : ℤ)) (hb_lift a) hsub
    obtain ⟨Ch1, hCh1_pos, hCh1⟩ := dampedDiv_fd_poly_bound two_pos ![1, 0]
      (fun i ↦ by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · norm_num
        · norm_num) hsub
    obtain ⟨Ch2, hCh2_pos, hCh2⟩ := dampedDiv_fd_poly_bound two_pos ![0, 1]
      (fun i ↦ by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · norm_num
        · norm_num) hsub
    set S_sum : ℝ := ∑ a : Fin 2 → ZMod M, ‖W a‖ * (Ca a + 2 * Ch1 + 2 * Ch2)
    have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun a _ ↦
      mul_nonneg (norm_nonneg _) (by linarith [hCa_pos a])
    refine ⟨2 ^ (N_s + 1) * (M : ℝ) ^ 2 * (S_sum + 1), by positivity, N_s + 3,
      fun τ hτ s hs ↦ ?_⟩
    rw [dampedEisenstein_one, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
    have hinvM : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    have hsum_bd : ‖∑ a : Fin 2 → ZMod M, W a *
        (dampedZeta (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s -
          2 * (a 0).val / M * dampedZeta ((τ : ℂ) / 2) τ s -
          2 * (a 1).val / M * dampedZeta ((1 : ℂ) / 2) τ s)‖ ≤ (S_sum + 1) * τ.im ^ 3 := by
      refine (norm_sum_le _ _).trans ?_
      have hle : ∑ a : Fin 2 → ZMod M,
          ‖W a * (dampedZeta (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s -
            2 * (a 0).val / M * dampedZeta ((τ : ℂ) / 2) τ s -
            2 * (a 1).val / M * dampedZeta ((1 : ℂ) / 2) τ s)‖ ≤ S_sum * τ.im ^ 3 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hz_a : ‖dampedZeta (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s‖ ≤ Ca a * τ.im ^ 3 := by
          simpa using (hCa a τ hτ s hs).2
        have hz_1 : ‖dampedZeta ((τ : ℂ) / 2) τ s‖ ≤ Ch1 * τ.im ^ 3 := by
          simpa using (hCh1 τ hτ s hs).2
        have hz_2 : ‖dampedZeta ((1 : ℂ) / 2) τ s‖ ≤ Ch2 * τ.im ^ 3 := by
          simpa using (hCh2 τ hτ s hs).2
        have hcoef0 : ‖(2 * (a 0).val / M : ℂ)‖ ≤ 2 := by
          rw [norm_div, norm_mul, norm_ofNat, Complex.norm_natCast, Complex.norm_natCast,
            div_le_iff₀ (by positivity)]
          have hlt : ((a 0).val : ℝ) ≤ M := by exact_mod_cast (a 0).val_lt.le
          linarith
        have hcoef1 : ‖(2 * (a 1).val / M : ℂ)‖ ≤ 2 := by
          rw [norm_div, norm_mul, norm_ofNat, Complex.norm_natCast, Complex.norm_natCast,
            div_le_iff₀ (by positivity)]
          have hlt : ((a 1).val : ℝ) ≤ M := by exact_mod_cast (a 1).val_lt.le
          linarith
        have hm1 : ‖(2 * (a 0).val / M : ℂ) * dampedZeta ((τ : ℂ) / 2) τ s‖ ≤
            2 * (Ch1 * τ.im ^ 3) := by
          rw [norm_mul]
          exact mul_le_mul hcoef0 hz_1 (norm_nonneg _) (by norm_num)
        have hm2 : ‖(2 * (a 1).val / M : ℂ) * dampedZeta ((1 : ℂ) / 2) τ s‖ ≤
            2 * (Ch2 * τ.im ^ 3) := by
          rw [norm_mul]
          exact mul_le_mul hcoef1 hz_2 (norm_nonneg _) (by norm_num)
        have ht0 := norm_sub_le
          (dampedZeta (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s -
            2 * (a 0).val / M * dampedZeta ((τ : ℂ) / 2) τ s)
          (2 * (a 1).val / M * dampedZeta ((1 : ℂ) / 2) τ s)
        have ht1 := norm_sub_le
          (dampedZeta (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s)
          (2 * (a 0).val / M * dampedZeta ((τ : ℂ) / 2) τ s)
        linarith
      have hp3 : 0 < τ.im ^ 3 := by positivity
      linarith
    have hprod1 : ‖(τ.im : ℂ) ^ s‖ * (M : ℝ)⁻¹ * ‖normSqCpow (M : ℂ) s‖ ≤
        2 ^ (N_s + 1) * τ.im ^ N_s * (M : ℝ) ^ 2 := by
      have hp1 := mul_le_mul (him_pow τ hτ s hs) hinvM (by positivity) (by positivity)
      have hp2 := mul_le_mul hp1 (hM_ns s hs) (by positivity) (by positivity)
      linarith
    calc ‖(τ.im : ℂ) ^ s‖ * (M : ℝ)⁻¹ * ‖normSqCpow (M : ℂ) s‖ * _
        ≤ (2 ^ (N_s + 1) * τ.im ^ N_s * (M : ℝ) ^ 2) * ((S_sum + 1) * τ.im ^ 3) :=
          mul_le_mul hprod1 hsum_bd (norm_nonneg _) (by positivity)
      _ = 2 ^ (N_s + 1) * (M : ℝ) ^ 2 * (S_sum + 1) * τ.im ^ (N_s + 3) := by
          rw [pow_add]
          ring
  | 2, _ =>
    have hb_lift : ∀ (a : Fin 2 → ZMod M) (i : Fin 2),
        0 ≤ ((a i).val : ℤ) ∧ ((a i).val : ℤ) < (M : ℤ) := fun a i ↦
      ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (a i).val_lt⟩
    choose Ca hCa_pos hCa using fun a : Fin 2 → ZMod M ↦
      dampedDiv_fd_poly_bound hM_pos (fun i ↦ ((a i).val : ℤ)) (hb_lift a) hsub
    set S_sum : ℝ := ∑ a : Fin 2 → ZMod M, ‖W a‖ * Ca a
    have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun a _ ↦
      mul_nonneg (norm_nonneg _) (hCa_pos a).le
    refine ⟨2 ^ (N_s + 1) * (M : ℝ) ^ 2 * (S_sum + 1), by positivity, N_s + 3,
      fun τ hτ s hs ↦ ?_⟩
    rw [dampedEisenstein_two, norm_mul, norm_mul, norm_mul, norm_inv, norm_pow,
      Complex.norm_natCast]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM_pos)
    have hinvM : ((M : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    have hsum_bd : ‖∑ a : Fin 2 → ZMod M, W a *
        dampedP (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s‖ ≤ (S_sum + 1) * τ.im ^ 3 := by
      refine (norm_sum_le _ _).trans ?_
      have hle : ∑ a : Fin 2 → ZMod M,
          ‖W a * dampedP (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s‖ ≤ S_sum * τ.im ^ 3 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [norm_mul, mul_assoc]
        have hp_a : ‖dampedP (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s‖ ≤ Ca a * τ.im ^ 3 := by
          simpa using (hCa a τ hτ s hs).1
        exact mul_le_mul_of_nonneg_left hp_a (norm_nonneg _)
      have hp3 : 0 < τ.im ^ 3 := by positivity
      linarith
    have hprod1 : ‖(τ.im : ℂ) ^ s‖ * ((M : ℝ) ^ 2)⁻¹ * ‖normSqCpow (M : ℂ) s‖ ≤
        2 ^ (N_s + 1) * τ.im ^ N_s * (M : ℝ) ^ 2 := by
      have hp1 := mul_le_mul (him_pow τ hτ s hs) hinvM (by positivity) (by positivity)
      have hp2 := mul_le_mul hp1 (hM_ns s hs) (by positivity) (by positivity)
      linarith
    calc ‖(τ.im : ℂ) ^ s‖ * ((M : ℝ) ^ 2)⁻¹ * ‖normSqCpow (M : ℂ) s‖ * _
        ≤ (2 ^ (N_s + 1) * τ.im ^ N_s * (M : ℝ) ^ 2) * ((S_sum + 1) * τ.im ^ 3) :=
          mul_le_mul hprod1 hsum_bd (norm_nonneg _) (by positivity)
      _ = 2 ^ (N_s + 1) * (M : ℝ) ^ 2 * (S_sum + 1) * τ.im ^ (N_s + 3) := by
          rw [pow_add]
          ring
  | m + 3, _ =>
    set Wsum : ℝ := ∑ b : Fin 2 → ZMod M, ‖W b‖
    have hW_nn : 0 ≤ Wsum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    set S_tail : ℝ := ∑' v : Fin 2 → ℤ, ‖v‖ ^ (-(13 / 5 : ℝ))
    set C_lat : ℝ := (Wsum + 1) * (2 ^ ((m + 3 : ℝ) + 2 * R)) * (S_tail + 1)
    refine ⟨2 ^ (N_s + 1) * C_lat, by positivity, N_s, fun τ hτ s hs ↦ ?_⟩
    obtain ⟨_, _, hfd_lo⟩ := fd_latPoint_bounds hτ
    obtain ⟨hs_dom, _, hs_norm⟩ := hall s hs
    have hs_hi : s.re ≤ R := by linarith [le_abs_self s.re, Complex.abs_re_le_norm s]
    rw [dampedEisenstein_add_three, norm_mul]
    have hS_sum : Summable fun v : Fin 2 → ℤ ↦ ‖v‖ ^ (-(13 / 5 : ℝ)) :=
      EisensteinSeries.summable_one_div_norm_rpow (by linarith : (2 : ℝ) < 13 / 5)
    have hsum_v := summable_norm_dampedLatTerm W (m + 3) τ (by
      have hm3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 m
      linarith)
    have htsum_bd : ‖∑' v : Fin 2 → ℤ,
        W ((↑) ∘ v) * (latPoint τ v) ^ (-((m + 3 : ℕ) : ℤ)) *
          normSqCpow (latPoint τ v) s‖ ≤ C_lat := by
      refine (norm_tsum_le_tsum_norm hsum_v).trans ?_
      have hterm_le : ∀ v : Fin 2 → ℤ,
          ‖W ((↑) ∘ v) * (latPoint τ v) ^ (-((m + 3 : ℕ) : ℤ)) * normSqCpow (latPoint τ v) s‖ ≤
            ((Wsum + 1) * 2 ^ ((m + 3 : ℝ) + 2 * R)) * ‖v‖ ^ (-(13 / 5 : ℝ)) := fun v ↦ by
        rcases eq_or_ne v 0 with rfl | hv0
        · have h0 : latPoint τ 0 = 0 := by simp [latPoint_zero]
          rw [h0, normSqCpow_zero_left, mul_zero, norm_zero]
          positivity
        · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
          have hv1 : (1 : ℝ) ≤ ‖v‖ := by
            have hi1 : (1 : ℝ) ≤ ‖v i₀‖ := by
              rw [Int.norm_eq_abs]
              exact_mod_cast Int.one_le_abs hi₀
            exact hi1.trans (norm_le_pi_norm v i₀)
          have hω_lo := hfd_lo v
          have hhalf_pos : 0 < (1 / 2 : ℝ) * ‖v‖ := by positivity
          have hω_pos : 0 < ‖latPoint τ v‖ := lt_of_lt_of_le hhalf_pos hω_lo
          have hω_ne : latPoint τ v ≠ 0 := norm_pos_iff.mp hω_pos
          rw [mul_assoc, norm_mul, norm_mul, norm_zpow, norm_normSqCpow hω_ne, ← Real.rpow_intCast,
            Int.cast_neg, Int.cast_natCast,
            ← Real.rpow_add hω_pos (-((m + 3 : ℕ) : ℝ)) (-2 * s.re)]
          have hm3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 m
          have h1 := Real.rpow_le_rpow_of_nonpos hhalf_pos hω_lo
            (by linarith : -((m + 3 : ℕ) : ℝ) + -2 * s.re ≤ 0)
          rw [Real.mul_rpow (by norm_num) (norm_nonneg v)] at h1
          have h2 : (1 / 2 : ℝ) ^ (-((m + 3 : ℕ) : ℝ) + -2 * s.re) ≤
              2 ^ ((m + 3 : ℝ) + 2 * R) := by
            have heq : (2 : ℝ) ^ ((m + 3 : ℝ) + 2 * R) =
                (1 / 2 : ℝ) ^ (-((m + 3 : ℕ) : ℝ) - 2 * R) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
              congr 1
              push_cast
              ring
            rw [heq]
            exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          have h3 : ‖v‖ ^ (-((m + 3 : ℕ) : ℝ) + -2 * s.re) ≤ ‖v‖ ^ (-(13 / 5 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
          have hW_le : ‖W ((↑) ∘ v)‖ ≤ Wsum + 1 :=
            (Finset.single_le_sum (f := fun b ↦ ‖W b‖) (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ _)).trans (by linarith)
          calc ‖W ((↑) ∘ v)‖ * ‖latPoint τ v‖ ^ (-((m + 3 : ℕ) : ℝ) + -2 * s.re)
              ≤ (Wsum + 1) * ((2 ^ ((m + 3 : ℝ) + 2 * R)) * ‖v‖ ^ (-(13 / 5 : ℝ))) :=
                mul_le_mul hW_le (h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity)))
                  (by positivity) (by positivity)
            _ = _ := by ring
      have hts := hsum_v.tsum_le_tsum hterm_le (hS_sum.mul_left _)
      rw [tsum_mul_left] at hts
      refine hts.trans ?_
      dsimp [C_lat, S_tail]
      nlinarith [hW_nn, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((m + 3 : ℝ) + 2 * R)]
    calc ‖(τ.im : ℂ) ^ s‖ * _
        ≤ (2 ^ (N_s + 1) * τ.im ^ N_s) * C_lat := by
          refine mul_le_mul (him_pow τ hτ s hs) ?_ (norm_nonneg _) (by positivity)
          simpa only [Nat.cast_add, Nat.cast_ofNat] using htsum_bd
      _ = 2 ^ (N_s + 1) * C_lat * τ.im ^ N_s := by ring

private theorem continuous_normSqCpow_of_ne_zero {X : Type*} [TopologicalSpace X] {g : X → ℂ}
    (hg : Continuous g) (hne : ∀ x, g x ≠ 0) (s : ℂ) :
    Continuous fun x ↦ normSqCpow (g x) s := by
  have heq : (fun x ↦ normSqCpow (g x) s) =
      fun x ↦ Complex.exp ((Real.log (Complex.normSq (g x)) : ℂ) * (-s)) :=
    funext fun x ↦ by rw [normSqCpow_def, ite_eq_right (hne x)]
  rw [heq]
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      ((Complex.continuous_normSq.comp hg).log fun x ↦ (Complex.normSq_pos.mpr (hne x)).ne')).mul
      continuous_const)

private theorem continuous_dampedDiv_left {K : ℕ} (hK : 0 < K) (b : Fin 2 → ℤ)
    (hb : ∀ i, 0 ≤ b i ∧ b i < (K : ℤ)) {s : ℂ} (hs : s ∈ dampedDom) :
    Continuous (fun τ : ℍ ↦ dampedP (((b 0 : ℂ) * τ + b 1) / K) τ s) ∧
    Continuous (fun τ : ℍ ↦ dampedZeta (((b 0 : ℂ) * τ + b 1) / K) τ s) := by
  have hu_cont : Continuous (fun τ : ℍ ↦ ((b 0 : ℂ) * τ + b 1) / K) :=
    ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).div_const _
  have hlat_cont : ∀ y : Fin 2 → ℤ, Continuous (fun τ : ℍ ↦ latPoint τ y) := fun y ↦
    (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
  have hlat_ne : ∀ {y : Fin 2 → ℤ}, y ≠ 0 → ∀ τ : ℍ, latPoint τ y ≠ 0 := fun {y} hy0 τ ↦
    norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (EisensteinSeries.r_pos τ) (norm_pos_iff.mpr hy0))
      (EisensteinSeries.r_mul_max_le τ hy0))
  have hP_cont_y : ∀ y : Fin 2 → ℤ,
      Continuous (fun τ : ℍ ↦ dampedPTerm (((b 0 : ℂ) * τ + b 1) / K) τ y s) := fun y ↦ by
    have h1 : Continuous (fun τ : ℍ ↦
        (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y) ^ (-2 : ℤ) *
          normSqCpow (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y) s) := by
      rcases divPoint_sub_latPoint_dichotomy hK b hb y with h0 | h1
      · have heq : (fun τ : ℍ ↦
            (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y) ^ (-2 : ℤ) *
              normSqCpow (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y) s) = fun _ ↦ 0 :=
          funext fun τ ↦ by rw [h0 τ, normSqCpow_zero_left, mul_zero]
        rw [heq]
        exact continuous_const
      · exact ((hu_cont.sub (hlat_cont y)).zpow₀ (-2) fun τ ↦ Or.inl (h1 τ).1).mul
          (continuous_normSqCpow_of_ne_zero (hu_cont.sub (hlat_cont y)) (fun τ ↦ (h1 τ).1) s)
    have h2 : Continuous (fun τ : ℍ ↦ (latPoint τ y) ^ (-2 : ℤ) * normSqCpow (latPoint τ y) s) := by
      rcases eq_or_ne y 0 with rfl | hy0
      · have heq : (fun τ : ℍ ↦ (latPoint τ 0) ^ (-2 : ℤ) * normSqCpow (latPoint τ 0) s) =
            fun _ ↦ 0 := funext fun τ ↦ by simp [latPoint_zero, normSqCpow_zero_left]
        rw [heq]
        exact continuous_const
      · exact ((hlat_cont y).zpow₀ (-2) fun τ ↦ Or.inl (hlat_ne hy0 τ)).mul
          (continuous_normSqCpow_of_ne_zero (hlat_cont y) (hlat_ne hy0) s)
    exact h1.sub h2
  have hZ_cont_y : ∀ y : Fin 2 → ℤ,
      Continuous (fun τ : ℍ ↦ dampedZetaTerm (((b 0 : ℂ) * τ + b 1) / K) τ y s) := fun y ↦ by
    have h1 : Continuous (fun τ : ℍ ↦
        (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y)⁻¹ *
          normSqCpow (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y) s) := by
      rcases divPoint_sub_latPoint_dichotomy hK b hb y with h0 | h1
      · have heq : (fun τ : ℍ ↦
            (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y)⁻¹ *
              normSqCpow (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y) s) = fun _ ↦ 0 :=
          funext fun τ ↦ by rw [h0 τ, normSqCpow_zero_left, mul_zero]
        rw [heq]
        exact continuous_const
      · exact ((hu_cont.sub (hlat_cont y)).inv₀ fun τ ↦ (h1 τ).1).mul
          (continuous_normSqCpow_of_ne_zero (hu_cont.sub (hlat_cont y)) (fun τ ↦ (h1 τ).1) s)
    have h2 : Continuous (fun τ : ℍ ↦
        (latPoint τ y)⁻¹ * normSqCpow (latPoint τ y) s +
          ((1 + s) * (((b 0 : ℂ) * τ + b 1) / K) * (latPoint τ y) ^ (-2 : ℤ) +
            s * conj (((b 0 : ℂ) * τ + b 1) / K) * (latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹) *
              normSqCpow (latPoint τ y) s) := by
      rcases eq_or_ne y 0 with rfl | hy0
      · have heq : (fun τ : ℍ ↦
            (latPoint τ 0)⁻¹ * normSqCpow (latPoint τ 0) s +
              ((1 + s) * (((b 0 : ℂ) * τ + b 1) / K) * (latPoint τ 0) ^ (-2 : ℤ) +
                s * conj (((b 0 : ℂ) * τ + b 1) / K) * (latPoint τ 0)⁻¹ *
                  (conj (latPoint τ 0))⁻¹) * normSqCpow (latPoint τ 0) s) = fun _ ↦ 0 :=
          funext fun τ ↦ by simp [latPoint_zero, normSqCpow_zero_left]
        rw [heq]
        exact continuous_const
      · have hl_inv := (hlat_cont y).inv₀ (hlat_ne hy0)
        have hl_z2 := (hlat_cont y).zpow₀ (-2) fun τ ↦ Or.inl (hlat_ne hy0 τ)
        have hcl_inv := (Complex.continuous_conj.comp (hlat_cont y)).inv₀
          fun τ ↦ (map_ne_zero (starRingEnd ℂ)).mpr (hlat_ne hy0 τ)
        have hns := continuous_normSqCpow_of_ne_zero (hlat_cont y) (hlat_ne hy0) s
        exact (hl_inv.mul hns).add
          ((((continuous_const.mul hu_cont).mul hl_z2).add
            (((continuous_const.mul (Complex.continuous_conj.comp hu_cont)).mul hl_inv).mul
              hcl_inv)).mul hns)
    have heq : (fun τ : ℍ ↦ dampedZetaTerm (((b 0 : ℂ) * τ + b 1) / K) τ y s) =
        fun τ : ℍ ↦ (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y)⁻¹ *
          normSqCpow (((b 0 : ℂ) * τ + b 1) / K - latPoint τ y) s +
          ((latPoint τ y)⁻¹ * normSqCpow (latPoint τ y) s +
            ((1 + s) * (((b 0 : ℂ) * τ + b 1) / K) * (latPoint τ y) ^ (-2 : ℤ) +
              s * conj (((b 0 : ℂ) * τ + b 1) / K) * (latPoint τ y)⁻¹ *
                (conj (latPoint τ y))⁻¹) * normSqCpow (latPoint τ y) s) :=
      funext fun τ ↦ by simp only [dampedZetaTerm_def, add_assoc]
    rw [heq]
    exact h1.add h2
  have hunif : ∀ (term : (Fin 2 → ℤ) → ℍ → ℂ),
      (∀ y, Continuous (term y)) →
      (∀ {τ : ℍ} {y : Fin 2 → ℤ},
        2 * ‖((b 0 : ℂ) * τ + b 1) / K‖ ≤ ‖latPoint τ y‖ → y ≠ 0 →
        ‖term y τ‖ ≤ (200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖)) *
          (1 + ‖((b 0 : ℂ) * τ + b 1) / K‖) ^ 2 * ‖latPoint τ y‖ ^ (-3 - 2 * s.re)) →
      Continuous (fun τ : ℍ ↦ ∑' y, term y τ) := by
    intro term hcont htail
    refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
    obtain ⟨S, hS, hS_nhds⟩ := exists_compact_mem_nhds τ₀
    refine ContinuousOn.continuousAt ?_ hS_nhds
    obtain ⟨A, B_v, hBv, HAB⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hS
    obtain ⟨M_u, hMu⟩ := hS.exists_bound_of_continuousOn hu_cont.continuousOn
    set r₀ := min (EisensteinSeries.r ⟨⟨A, B_v⟩, hBv⟩) 1
    have hr₀ : 0 < r₀ := lt_min (EisensteinSeries.r_pos _) one_pos
    set U : ℝ := |M_u| + 1
    obtain ⟨B_box, hceil, hB1⟩ : ∃ B_box : ℕ, 2 * U / r₀ < (B_box : ℝ) ∧ (1 : ℝ) ≤ (B_box : ℝ) :=
      ⟨Nat.ceil (2 * U / r₀) + 1, by
        push_cast
        linarith [Nat.le_ceil (2 * U / r₀)],
        by exact_mod_cast Nat.le_add_left 1 _⟩
    have hlim : TendstoUniformlyOn (fun (F : Finset (Fin 2 → ℤ)) (τ : ℍ) ↦ ∑ y ∈ F, term y τ)
        (fun τ : ℍ ↦ ∑' y, term y τ) atTop S := by
      refine tendstoUniformlyOn_tsum_of_cofinite_eventually
        (u := fun y ↦ ((200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖)) * (1 + U) ^ 2 *
          r₀ ^ (-3 - 2 * s.re)) * ‖y‖ ^ (-(13 / 5 : ℝ)))
        ((EisensteinSeries.summable_one_div_norm_rpow
          (by linarith : (2 : ℝ) < 13 / 5)).mul_left _) ?_
      have hev : ∀ᶠ y : Fin 2 → ℤ in cofinite, (B_box : ℝ) < ‖y‖ := by
        rw [← cocompact_eq_cofinite]
        exact tendsto_norm_cocompact_atTop.eventually_gt_atTop _
      filter_upwards [hev] with y hy τ hτS
      have hy1 : (1 : ℝ) ≤ ‖y‖ := by linarith
      have hy_pos : 0 < ‖y‖ := by linarith
      have hy0 : y ≠ 0 := norm_pos_iff.mp hy_pos
      have hr_lo : r₀ * ‖y‖ ≤ ‖latPoint τ y‖ := by
        have hr1 : r₀ ≤ EisensteinSeries.r ⟨⟨A, B_v⟩, hBv⟩ := min_le_left _ _
        have hr2 := EisensteinSeries.r_lower_bound_on_verticalStrip τ hBv (HAB hτS)
        exact (mul_le_mul_of_nonneg_right (hr1.trans hr2) (norm_nonneg y)).trans
          (EisensteinSeries.r_mul_max_le τ hy0)
      have huU : ‖((b 0 : ℂ) * τ + b 1) / K‖ ≤ U := by
        dsimp [U]
        linarith [hMu τ hτS, le_abs_self M_u]
      have hmul : 2 * U < r₀ * (B_box : ℝ) := (div_lt_iff₀' hr₀).mp hceil
      have h2u : 2 * ‖((b 0 : ℂ) * τ + b 1) / K‖ ≤ ‖latPoint τ y‖ := by nlinarith
      have ht := htail h2u hy0
      have hd : -1 / 5 < s.re := hs
      have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hr₀ hy_pos) hr_lo
        (by linarith : -3 - 2 * s.re ≤ 0)
      rw [Real.mul_rpow hr₀.le (norm_nonneg y)] at h1
      have h3 : ‖y‖ ^ (-3 - 2 * s.re) ≤ ‖y‖ ^ (-(13 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
      have hpow : ‖latPoint τ y‖ ^ (-3 - 2 * s.re) ≤
          r₀ ^ (-3 - 2 * s.re) * ‖y‖ ^ (-(13 / 5 : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      have h1U : (1 + ‖((b 0 : ℂ) * τ + b 1) / K‖) ^ 2 ≤ (1 + U) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc ‖term y τ‖
          ≤ (200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖)) * (1 + U) ^ 2 *
              (r₀ ^ (-3 - 2 * s.re) * ‖y‖ ^ (-(13 / 5 : ℝ))) :=
            ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1U (by positivity)) hpow
              (by positivity) (by positivity))
        _ = _ := by ring
    exact hlim.continuousOn (Filter.Frequently.of_forall fun F ↦ by
      have hc : Continuous (fun τ : ℍ ↦ ∑ y ∈ F, term y τ) := by fun_prop
      exact hc.continuousOn)
  refine ⟨hunif (fun y τ ↦ dampedPTerm (((b 0 : ℂ) * τ + b 1) / K) τ y s) hP_cont_y ?_,
    hunif (fun y τ ↦ dampedZetaTerm (((b 0 : ℂ) * τ + b 1) / K) τ y s) hZ_cont_y ?_⟩
  · intro τ y h2u hy0
    refine (norm_dampedPTerm_tail hs h2u hy0).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1s : 80 * (1 + ‖s‖) ≤ 200 * (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
    have hu1 : ‖((b 0 : ℂ) * τ + b 1) / K‖ ≤ (1 + ‖((b 0 : ℂ) * τ + b 1) / K‖) ^ 2 := by
      nlinarith [norm_nonneg (((b 0 : ℂ) * τ + b 1) / K)]
    have hexp_pos : 0 < Real.exp (2 * ‖s‖) := Real.exp_pos _
    nlinarith [mul_le_mul h1s hu1 (norm_nonneg _) (by positivity)]
  · intro τ y h2u hy0
    refine (norm_dampedZetaTerm_tail hs h2u hy0).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

/-- Continuity on $\mathbb{H}$ of `τ ↦ dampedEisenstein W j τ s` for every fixed
$s \in \mathrm{dampedDom}$
and weight $j \ge 1$. -/
theorem continuous_dampedEisenstein_left {M : ℕ} [NeZero M] (W : (Fin 2 → ZMod M) → ℂ)
    (j : ℕ) (hj : 1 ≤ j) {s : ℂ} (hs : s ∈ dampedDom) :
    Continuous fun τ : ℍ ↦ dampedEisenstein W j τ s := by
  have him_cont : Continuous fun τ : ℍ ↦ (τ.im : ℂ) ^ s := by
    have heq : (fun τ : ℍ ↦ (τ.im : ℂ) ^ s) =
        fun τ : ℍ ↦ Complex.exp ((Real.log τ.im : ℂ) * s) := funext fun τ ↦ by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr τ.im_ne_zero),
        ← Complex.ofReal_log τ.im_pos.le]
    rw [heq]
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (UpperHalfPlane.continuous_im.log fun τ ↦ τ.im_ne_zero)).mul continuous_const)
  have hM_pos : 0 < M := NeZero.pos M
  have hb_lift : ∀ (a : Fin 2 → ZMod M) (i : Fin 2),
      0 ≤ ((a i).val : ℤ) ∧ ((a i).val : ℤ) < (M : ℤ) := fun a i ↦
    ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (a i).val_lt⟩
  match j, hj with
  | 1, _ =>
    refine ((him_cont.mul continuous_const).mul continuous_const).mul ?_
    have hterm_c : ∀ a : Fin 2 → ZMod M, Continuous (fun τ : ℍ ↦ W a *
        (dampedZeta (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s -
          2 * (a 0).val / M * dampedZeta ((τ : ℂ) / 2) τ s -
          2 * (a 1).val / M * dampedZeta ((1 : ℂ) / 2) τ s)) := fun a ↦ by
      have hc_a : Continuous (fun τ : ℍ ↦
          dampedZeta (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s) := by
        simpa using (continuous_dampedDiv_left hM_pos _ (hb_lift a) hs).2
      have hc_1 : Continuous (fun τ : ℍ ↦ dampedZeta ((τ : ℂ) / 2) τ s) := by
        simpa using (continuous_dampedDiv_left two_pos ![1, 0]
          (fun i ↦ by
            rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
            · norm_num
            · norm_num) hs).2
      have hc_2 : Continuous (fun τ : ℍ ↦ dampedZeta ((1 : ℂ) / 2) τ s) := by
        simpa using (continuous_dampedDiv_left two_pos ![0, 1]
          (fun i ↦ by
            rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
            · norm_num
            · norm_num) hs).2
      exact continuous_const.mul ((hc_a.sub (continuous_const.mul hc_1)).sub
        (continuous_const.mul hc_2))
    fun_prop
  | 2, _ =>
    refine ((him_cont.mul continuous_const).mul continuous_const).mul ?_
    have hterm_c : ∀ a : Fin 2 → ZMod M, Continuous (fun τ : ℍ ↦ W a *
        dampedP (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s) := fun a ↦ by
      have hc_a : Continuous (fun τ : ℍ ↦
          dampedP (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s) := by
        simpa using (continuous_dampedDiv_left hM_pos _ (hb_lift a) hs).1
      exact continuous_const.mul hc_a
    fun_prop
  | m + 3, _ =>
    rw [funext fun τ ↦ dampedEisenstein_add_three W m τ s]
    refine him_cont.mul ?_
    refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
    obtain ⟨S, hS, hS_nhds⟩ := exists_compact_mem_nhds τ₀
    refine ContinuousOn.continuousAt ?_ hS_nhds
    obtain ⟨A, B_v, hBv, HAB⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hS
    set r₀ := EisensteinSeries.r ⟨⟨A, B_v⟩, hBv⟩
    have hr₀ : 0 < r₀ := EisensteinSeries.r_pos _
    set Wsum : ℝ := ∑ b : Fin 2 → ZMod M, ‖W b‖
    have h2 : (2 : ℝ) < ((m + 3 : ℕ) : ℝ) + 2 * s.re := by
      have hm3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 m
      have hd : -1 / 5 < s.re := hs
      linarith
    have hlim : TendstoUniformlyOn
        (fun (F : Finset (Fin 2 → ℤ)) (τ : ℍ) ↦
          ∑ v ∈ F, W ((↑) ∘ v) * (latPoint τ v) ^ (-((m + 3 : ℕ) : ℤ)) *
            normSqCpow (latPoint τ v) s)
        (fun τ : ℍ ↦ ∑' v : Fin 2 → ℤ,
          W ((↑) ∘ v) * (latPoint τ v) ^ (-((m + 3 : ℕ) : ℤ)) * normSqCpow (latPoint τ v) s)
        atTop S := by
      refine tendstoUniformlyOn_tsum
        (hu := ((EisensteinSeries.summable_one_div_norm_rpow h2).mul_left
          (r₀ ^ (-(((m + 3 : ℕ) : ℝ) + 2 * s.re)))).mul_left Wsum) fun v τ hτS ↦ ?_
      rcases eq_or_ne v 0 with rfl | hv0
      · have h0 : latPoint τ 0 = 0 := by simp [latPoint_zero]
        rw [h0, normSqCpow_zero_left, mul_zero, norm_zero]
        positivity
      · have hr_lo : r₀ * ‖v‖ ≤ ‖latPoint τ v‖ :=
          (mul_le_mul_of_nonneg_right
            (EisensteinSeries.r_lower_bound_on_verticalStrip τ hBv (HAB hτS))
            (norm_nonneg v)).trans (EisensteinSeries.r_mul_max_le τ hv0)
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hω_pos : 0 < ‖latPoint τ v‖ := lt_of_lt_of_le (mul_pos hr₀ hv_pos) hr_lo
        have hω_ne : latPoint τ v ≠ 0 := norm_pos_iff.mp hω_pos
        rw [mul_assoc, norm_mul, norm_mul, norm_zpow, norm_normSqCpow hω_ne, ← Real.rpow_intCast,
          Int.cast_neg, Int.cast_natCast,
          ← Real.rpow_add hω_pos (-((m + 3 : ℕ) : ℝ)) (-2 * s.re),
          show -((m + 3 : ℕ) : ℝ) + -2 * s.re = -(((m + 3 : ℕ) : ℝ) + 2 * s.re) by ring]
        have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hr₀ hv_pos) hr_lo
          (by linarith : -(((m + 3 : ℕ) : ℝ) + 2 * s.re) ≤ 0)
        rw [Real.mul_rpow hr₀.le hv_pos.le] at h1
        have hW_le : ‖W ((↑) ∘ v)‖ ≤ Wsum :=
          Finset.single_le_sum (f := fun b ↦ ‖W b‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
        exact mul_le_mul hW_le h1 (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    refine hlim.continuousOn (Filter.Frequently.of_forall fun F ↦ ?_)
    have hterm_c : ∀ v : Fin 2 → ℤ, Continuous (fun τ : ℍ ↦
        W ((↑) ∘ v) * (latPoint τ v) ^ (-((m + 3 : ℕ) : ℤ)) *
          normSqCpow (latPoint τ v) s) := fun v ↦ by
      rcases eq_or_ne v 0 with rfl | hv0
      · have heq : (fun τ : ℍ ↦
            W ((↑) ∘ (0 : Fin 2 → ℤ)) * (latPoint τ 0) ^ (-((m + 3 : ℕ) : ℤ)) *
              normSqCpow (latPoint τ 0) s) = fun _ ↦ 0 :=
          funext fun τ ↦ by simp [latPoint_zero, normSqCpow_zero_left]
        rw [heq]
        exact continuous_const
      · have hl_cont : Continuous (fun τ : ℍ ↦ latPoint τ v) :=
          (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
        have hl_ne : ∀ τ : ℍ, latPoint τ v ≠ 0 := fun τ ↦
          norm_pos_iff.mp (lt_of_lt_of_le
            (mul_pos (EisensteinSeries.r_pos τ) (norm_pos_iff.mpr hv0))
            (EisensteinSeries.r_mul_max_le τ hv0))
        exact (continuous_const.mul (hl_cont.zpow₀ _ fun τ ↦ Or.inl (hl_ne τ))).mul
          (continuous_normSqCpow_of_ne_zero hl_cont hl_ne s)
    have hc : Continuous (fun τ : ℍ ↦
        ∑ v ∈ F, W ((↑) ∘ v) * (latPoint τ v) ^ (-((m + 3 : ℕ) : ℤ)) *
          normSqCpow (latPoint τ v) s) :=
      by fun_prop
    exact hc.continuousOn

end PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
