/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszKernelCalculus
public import PaperLib.Analysis.QuantitativeRectifiability.HeatGraph

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Harmonicity and Orthogonal Covariance of the Off-Set Riesz Potential

This module proves that for any measure `μ` with `n`-dimensional upper growth, every coordinate
function `w ↦ (rieszDiff n μ w z₀) j` satisfies `IsHarmonicOn` away from `spt μ`, bounds the
Hilbert–Schmidt gradient energy by `(n + 1) * ‖rieszFieldGrad n μ w‖ ^ 2`, and records orthogonal
covariance of `rieszDiff`, `rieszFieldGrad`, and `Metric.infDist` under linear isometries.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

section RieszSecondDeriv

variable {n : ℕ}

/-- Second partial derivative $\partial_k \partial_m (K_n)_j(z)$ of the $j$-th coordinate of the
vector Riesz kernel $K_n(z) = \|z\|^{-n-1} z$. -/
noncomputable def rieszKernelDeriv2 (n : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1)))
    (k m j : Fin (n + 1)) : ℝ :=
  -((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) *
      (z k * (if j = m then 1 else 0) + z j * (if k = m then 1 else 0) +
        z m * (if j = k then 1 else 0)) +
    ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * z k * z j * z m

lemma rieszKernelDeriv2_def (n : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1)))
    (k m j : Fin (n + 1)) :
    rieszKernelDeriv2 n z k m j =
      -((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) *
          (z k * (if j = m then 1 else 0) + z j * (if k = m then 1 else 0) +
            z m * (if j = k then 1 else 0)) +
        ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * z k * z j * z m := rfl

lemma rieszKernelDeriv2_symm (z : EuclideanSpace ℝ (Fin (n + 1))) (k m j : Fin (n + 1)) :
    rieszKernelDeriv2 n z k m j = rieszKernelDeriv2 n z m k j := by
  simp only [rieszKernelDeriv2_def, eq_comm (a := k) (b := m)]
  ring

/-- Pointwise harmonicity of every coordinate of the vector Riesz kernel away from `0`:
$\sum_k \partial_k^2 (K_n)_j(z) = 0$ for $z \ne 0$. -/
lemma sum_rieszKernelDeriv2_diag {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0)
    (j : Fin (n + 1)) :
    ∑ k : Fin (n + 1), rieszKernelDeriv2 n z k k j = 0 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_sq : ∑ k : Fin (n + 1), (z k) ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hsum1 : ∑ k : Fin (n + 1),
      (z k * (if j = k then (1 : ℝ) else 0) + z j * (if k = k then 1 else 0) +
        z k * (if j = k then 1 else 0)) = ((n : ℝ) + 3) * z j := by
    simp only [↓reduceIte, mul_one, Finset.sum_add_distrib]
    have hjk : ∑ k : Fin (n + 1), z k * (if j = k then (1 : ℝ) else 0) = z j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hjk, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hsum2 : ∑ k : Fin (n + 1),
      ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * z k * z j * z k =
      ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 3) * z j := by
    have hfac : ∀ k : Fin (n + 1),
        ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * z k * z j * z k =
        (((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * z j) * (z k) ^ 2 := fun k ↦ by
      ring
    simp_rw [hfac, ← Finset.mul_sum, hnorm_sq]
    have hexp : ‖z‖ ^ (-(n : ℝ) - 5) * ‖z‖ ^ 2 = ‖z‖ ^ (-(n : ℝ) - 3) := by
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hz_pos]
      congr 1; push_cast; ring
    calc (((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * z j) * ‖z‖ ^ 2
        = ((n : ℝ) + 1) * ((n : ℝ) + 3) * (‖z‖ ^ (-(n : ℝ) - 5) * ‖z‖ ^ 2) * z j := by ring
      _ = ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 3) * z j := by rw [hexp]
  have hsplit : ∑ k : Fin (n + 1), rieszKernelDeriv2 n z k k j =
      (-(((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3))) *
        (∑ k : Fin (n + 1), (z k * (if j = k then (1 : ℝ) else 0) +
          z j * (if k = k then 1 else 0) + z k * (if j = k then 1 else 0))) +
      ∑ k : Fin (n + 1),
        ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * z k * z j * z k := by
    have hterm : ∀ k : Fin (n + 1), rieszKernelDeriv2 n z k k j =
        (-(((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3))) *
          (z k * (if j = k then (1 : ℝ) else 0) +
            z j * (if k = k then 1 else 0) + z k * (if j = k then 1 else 0)) +
        ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * z k * z j * z k := fun k ↦ by
      rw [rieszKernelDeriv2_def]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, hsum1, hsum2]; ring

/-- Pointwise decay bound $|\partial_k \partial_m (K_n)_j(z)| \le (n + 1)(n + 6) \|z\|^{-n-2}$. -/
lemma abs_rieszKernelDeriv2_le {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0)
    (k m j : Fin (n + 1)) :
    |rieszKernelDeriv2 n z k m j| ≤
      ((n : ℝ) + 1) * ((n : ℝ) + 6) * ‖z‖ ^ (-(n : ℝ) - 2) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hk : |z k| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k
  have hm : |z m| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z m
  have hj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  have hite : ∀ a b : Fin (n + 1), |(if a = b then (1 : ℝ) else 0)| ≤ 1 := fun a b ↦ by
    split_ifs <;> norm_num
  have h1 : |z k * (if j = m then (1 : ℝ) else 0) + z j * (if k = m then 1 else 0) +
      z m * (if j = k then 1 else 0)| ≤ 3 * ‖z‖ := by
    have ha : |z k * (if j = m then (1 : ℝ) else 0)| ≤ ‖z‖ := by
      rw [abs_mul]; nlinarith [hite j m, abs_nonneg (z k)]
    have hb : |z j * (if k = m then (1 : ℝ) else 0)| ≤ ‖z‖ := by
      rw [abs_mul]; nlinarith [hite k m, abs_nonneg (z j)]
    have hc : |z m * (if j = k then (1 : ℝ) else 0)| ≤ ‖z‖ := by
      rw [abs_mul]; nlinarith [hite j k, abs_nonneg (z m)]
    calc |z k * (if j = m then (1 : ℝ) else 0) + z j * (if k = m then 1 else 0) +
            z m * (if j = k then 1 else 0)|
        ≤ |z k * (if j = m then (1 : ℝ) else 0) + z j * (if k = m then 1 else 0)| +
            |z m * (if j = k then (1 : ℝ) else 0)| := abs_add_le _ _
      _ ≤ |z k * (if j = m then (1 : ℝ) else 0)| + |z j * (if k = m then 1 else 0)| +
            |z m * (if j = k then 1 else 0)| := by
          have hab := abs_add_le (z k * (if j = m then (1 : ℝ) else 0))
            (z j * (if k = m then 1 else 0))
          linarith
      _ ≤ 3 * ‖z‖ := by linarith
  have h2 : |z k * z j * z m| ≤ ‖z‖ ^ 3 := by
    rw [abs_mul, abs_mul]
    have hkj : |z k| * |z j| ≤ ‖z‖ ^ 2 := by
      nlinarith [abs_nonneg (z k), abs_nonneg (z j)]
    calc |z k| * |z j| * |z m| ≤ ‖z‖ ^ 2 * ‖z‖ :=
          mul_le_mul hkj hm (abs_nonneg _) (sq_nonneg _)
      _ = ‖z‖ ^ 3 := by ring
  have hexp3 : ‖z‖ ^ (-(n : ℝ) - 3) * ‖z‖ = ‖z‖ ^ (-(n : ℝ) - 2) := by
    rw [show ‖z‖ ^ (-(n : ℝ) - 3) * ‖z‖ = ‖z‖ ^ (-(n : ℝ) - 3) * ‖z‖ ^ (1 : ℝ) by
      rw [Real.rpow_one], ← Real.rpow_add hz_pos]
    congr 1; ring
  have hexp5 : ‖z‖ ^ (-(n : ℝ) - 5) * ‖z‖ ^ 3 = ‖z‖ ^ (-(n : ℝ) - 2) := by
    rw [← Real.rpow_natCast ‖z‖ 3, ← Real.rpow_add hz_pos]; congr 1; push_cast; ring
  rw [rieszKernelDeriv2_def]
  calc |-(↑n + 1) * ‖z‖ ^ (-(n : ℝ) - 3) *
            (z k * (if j = m then 1 else 0) + z j * (if k = m then 1 else 0) +
              z m * (if j = k then 1 else 0)) +
          ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * z k * z j * z m|
      ≤ |-(↑n + 1) * ‖z‖ ^ (-(n : ℝ) - 3) *
            (z k * (if j = m then 1 else 0) + z j * (if k = m then 1 else 0) +
              z m * (if j = k then 1 else 0))| +
          |((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * z k * z j * z m| :=
        abs_add_le _ _
    _ = ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) *
            |z k * (if j = m then (1 : ℝ) else 0) + z j * (if k = m then 1 else 0) +
              z m * (if j = k then 1 else 0)| +
          ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * |z k * z j * z m| := by
        have hp1 : 0 ≤ ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) := by positivity
        have hp2 : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) := by positivity
        rw [show -(↑n + 1) * ‖z‖ ^ (-(n : ℝ) - 3) *
              (z k * (if j = m then 1 else 0) + z j * (if k = m then 1 else 0) +
                z m * (if j = k then 1 else 0)) =
            -(((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) *
              (z k * (if j = m then 1 else 0) + z j * (if k = m then 1 else 0) +
                z m * (if j = k then 1 else 0))) by ring,
          abs_neg, abs_mul, abs_of_nonneg hp1,
          show ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * z k * z j * z m =
            (((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5)) * (z k * z j * z m) by ring,
          abs_mul, abs_of_nonneg hp2]
    _ ≤ ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * (3 * ‖z‖) +
          ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * ‖z‖ ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = ((n : ℝ) + 1) * ((n : ℝ) + 6) * ‖z‖ ^ (-(n : ℝ) - 2) := by
        rw [show ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * (3 * ‖z‖) =
              3 * ((n : ℝ) + 1) * (‖z‖ ^ (-(n : ℝ) - 3) * ‖z‖) by ring,
          show ((n : ℝ) + 1) * ((n : ℝ) + 3) * ‖z‖ ^ (-(n : ℝ) - 5) * ‖z‖ ^ 3 =
              ((n : ℝ) + 1) * ((n : ℝ) + 3) * (‖z‖ ^ (-(n : ℝ) - 5) * ‖z‖ ^ 3) by ring,
          hexp3, hexp5]
        ring

lemma continuousOn_rieszKernelDeriv2 (k m j : Fin (n + 1)) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ rieszKernelDeriv2 n z k m j)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hnorm : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖) ({0}ᶜ) :=
    continuous_norm.continuousOn
  have hp3 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖ ^ (-(n : ℝ) - 3))
      ({0}ᶜ) :=
    hnorm.rpow_const fun z hz ↦ Or.inl (norm_ne_zero_iff.mpr hz)
  have hp5 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖ ^ (-(n : ℝ) - 5))
      ({0}ᶜ) :=
    hnorm.rpow_const fun z hz ↦ Or.inl (norm_ne_zero_iff.mpr hz)
  have hpk : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z k) ({0}ᶜ) :=
    (EuclideanSpace.proj k).continuous.continuousOn
  have hpj : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z j) ({0}ᶜ) :=
    (EuclideanSpace.proj j).continuous.continuousOn
  have hpm : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z m) ({0}ᶜ) :=
    (EuclideanSpace.proj m).continuous.continuousOn
  simp only [rieszKernelDeriv2_def]
  exact ((continuousOn_const.mul hp3).mul
    (((hpk.mul continuousOn_const).add (hpj.mul continuousOn_const)).add
      (hpm.mul continuousOn_const))).add
    ((((continuousOn_const.mul hp5).mul hpk).mul hpj).mul hpm)

private lemma hasFDerivAt_norm_rpow {p : ℝ} {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ p)
      ((p * ‖z‖ ^ (p - 2)) • innerSL ℝ z) z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (p / 2))
      ((p / 2) * (‖z‖ ^ 2) ^ (p / 2 - 1)) (‖z‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (sq_pos_of_pos hz_pos).ne')
  have hcomp := hpow.comp_hasFDerivAt z hsq
  have heq : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (‖x‖ ^ 2) ^ (p / 2)) =
      fun x ↦ ‖x‖ ^ p := by
    ext x
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
    congr 1; push_cast; ring
  refine (hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (congrFun heq x).symm)).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hpow2 : (‖z‖ ^ 2) ^ (p / 2 - 1) = ‖z‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz_pos.le]
    congr 1; push_cast; ring
  rw [hpow2]; ring

/-- Explicit Fréchet derivative of $z \mapsto (D K_n(z)(e_m))_j$ at $z \ne 0$. -/
lemma hasFDerivAt_rieszKernelDeriv_coord {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0)
    (m j : Fin (n + 1)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (rieszKernelDeriv n x (EuclideanSpace.single m 1)) j)
      (∑ k : Fin (n + 1), rieszKernelDeriv2 n z k m j •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) z := by
  have hrew : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (rieszKernelDeriv n x (EuclideanSpace.single m 1)) j) =
      fun x ↦ ‖x‖ ^ (-(n : ℝ) - 1) * (if j = m then (1 : ℝ) else 0) -
        (((n : ℝ) + 1) * ‖x‖ ^ (-(n : ℝ) - 3) * x m * x j) := by
    ext x
    rw [rieszKernelDeriv_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
      one_mul, EuclideanSpace.single, PiLp.single_apply]
    by_cases hjm : j = m <;> simp [hjm]
  rw [hrew]
  have h1 := (hasFDerivAt_norm_rpow (p := -(n : ℝ) - 1) hz).mul_const
    (if j = m then (1 : ℝ) else 0)
  have h2a := (hasFDerivAt_norm_rpow (p := -(n : ℝ) - 3) hz).const_mul ((n : ℝ) + 1)
  have h2b := h2a.mul (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt
  have h2 := h2b.mul (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt
  refine (h1.sub h2).congr_fderiv ?_
  ext v
  have hinner : ⟪z, v⟫ = ∑ k : Fin (n + 1), z k * v k := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have hvm : v m = ∑ k : Fin (n + 1), (if k = m then (1 : ℝ) else 0) * v k := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [hkm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hvj : v j = ∑ k : Fin (n + 1), (if j = k then (1 : ℝ) else 0) * v k := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hclm : (∑ k : Fin (n + 1), rieszKernelDeriv2 n z k m j •
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) v =
      ∑ k : Fin (n + 1), rieszKernelDeriv2 n z k m j * v k := by
    change (ContinuousLinearMap.apply ℝ ℝ v) (∑ k : Fin (n + 1), rieszKernelDeriv2 n z k m j •
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) = _
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, ContinuousLinearMap.apply_apply, smul_eq_mul]; rfl
  rw [hclm]
  simp only [_root_.sub_apply, add_apply, smul_apply, innerSL_apply_apply, PiLp.proj_apply,
    smul_eq_mul, Pi.mul_apply]
  rw [show (-(n : ℝ) - 1 - 2) = -(n : ℝ) - 3 by ring,
    show (-(n : ℝ) - 3 - 2) = -(n : ℝ) - 5 by ring, hinner]
  conv_lhs => rw [hvm, hvj]
  simp only [rieszKernelDeriv2_def, add_mul, mul_add, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end RieszSecondDeriv

section RieszFieldHarmonic

variable {n : ℕ}

/-- Second partial derivative field of the off-set vector Riesz potential:
$\partial_k \partial_m (V_\mu)_j(w) = \int \partial_k \partial_m (K_n)_j(w - y)\,d\mu(y)$. -/
noncomputable def rieszFieldHess (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (k m j : Fin (n + 1)) (w : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ y, rieszKernelDeriv2 n (w - y) k m j ∂μ

lemma rieszFieldHess_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (k m j : Fin (n + 1)) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszFieldHess n μ k m j w = ∫ y, rieszKernelDeriv2 n (w - y) k m j ∂μ := rfl

lemma integrable_rieszKernelDeriv2_of_measure_ball_zero {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n C μ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hzero : μ (Metric.ball x δ) = 0) (k m j : Fin (n + 1)) :
    Integrable (fun y ↦ rieszKernelDeriv2 n (x - y) k m j) μ := by
  have hcont : ContinuousOn (fun y ↦ rieszKernelDeriv2 n (x - y) k m j) (Metric.ball x δ)ᶜ :=
    (continuousOn_rieszKernelDeriv2 k m j).comp (continuous_const.sub continuous_id).continuousOn
      fun y hy ↦ by
        rw [mem_compl_iff, mem_singleton_iff, sub_eq_zero]
        rintro rfl
        exact hy (Metric.mem_ball_self hδ)
  have hμ_eq : μ.restrict (Metric.ball x δ)ᶜ = μ :=
    Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.mpr (by rw [Set.ofPred_mem_eq, compl_compl]; exact hzero))
  refine ⟨by rw [← hμ_eq]; exact hcont.aestronglyMeasurable measurableSet_ball.compl, ?_⟩
  rw [HasFiniteIntegral, ← hμ_eq]
  have hle : ∫⁻ y in (Metric.ball x δ)ᶜ, ‖rieszKernelDeriv2 n (x - y) k m j‖ₑ ∂μ ≤
      ∫⁻ y in (Metric.ball x δ)ᶜ,
        ENNReal.ofReal ((((n : ℝ) + 1) * ((n : ℝ) + 6) * δ⁻¹) *
          ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ := by
    refine setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
    have hge : δ ≤ ‖x - y‖ := by
      rwa [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
    have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le hδ hge
    have hne : x - y ≠ 0 := norm_pos_iff.mp hpos
    refine ENNReal.ofReal_le_ofReal ((abs_rieszKernelDeriv2_le hne k m j).trans ?_)
    have hpow : ‖x - y‖ ^ (-(n : ℝ) - 2) = ‖x - y‖⁻¹ * ‖x - y‖ ^ (-(n : ℝ) - 1) := by
      rw [← Real.rpow_neg_one ‖x - y‖, ← Real.rpow_add hpos]; congr 1; ring
    have hinv : ‖x - y‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hge
    rw [hpow]
    calc ((n : ℝ) + 1) * ((n : ℝ) + 6) * (‖x - y‖⁻¹ * ‖x - y‖ ^ (-(n : ℝ) - 1))
        ≤ ((n : ℝ) + 1) * ((n : ℝ) + 6) * (δ⁻¹ * ‖x - y‖ ^ (-(n : ℝ) - 1)) := by gcongr
      _ = (((n : ℝ) + 1) * ((n : ℝ) + 6) * δ⁻¹) * ‖x - y‖ ^ (-(n : ℝ) - 1) := by ring
  refine hle.trans_lt ?_
  simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 6) * δ⁻¹)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((setLIntegral_rpow_neg_succ_le hμ x hδ).trans_lt ENNReal.ofReal_lt_top)

private lemma integrable_rpow_neg_succ_indicator {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n C μ)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ) :
    Integrable ((Metric.ball x₀ δ)ᶜ.indicator (fun y ↦ ‖x₀ - y‖ ^ (-(n : ℝ) - 1))) μ := by
  rw [integrable_indicator_iff measurableSet_ball.compl]
  have hcont : ContinuousOn (fun y ↦ ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) (Metric.ball x₀ δ)ᶜ :=
    ((continuous_const.sub continuous_id).norm.continuousOn).rpow_const fun y hy ↦ by
      left; change ‖x₀ - y‖ ≠ 0; rw [norm_ne_zero_iff, sub_ne_zero]
      rintro rfl; exact hy (Metric.mem_ball_self hδ)
  refine ⟨hcont.aestronglyMeasurable measurableSet_ball.compl, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : ∀ y ∈ (Metric.ball x₀ δ)ᶜ,
      ‖‖x₀ - y‖ ^ (-(n : ℝ) - 1)‖ₑ = ENNReal.ofReal (‖x₀ - y‖ ^ (-(n : ℝ) - 1)) := fun y _ ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [setLIntegral_congr_fun measurableSet_ball.compl hnorm]
  exact (setLIntegral_rpow_neg_succ_le hμ x₀ hδ).trans_lt ENNReal.ofReal_lt_top

/-- Continuity of `rieszFieldHess` away from `spt μ`. -/
lemma continuousAt_rieszFieldHess {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : HasUpperGrowth n C μ) {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hx₀ : μ (Metric.ball x₀ δ) = 0) (k m j : Fin (n + 1)) :
    ContinuousAt (rieszFieldHess n μ k m j) x₀ := by
  let s : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x₀ (δ / 2)
  have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hδ)
  have hs_zero : ∀ x ∈ s, μ (Metric.ball x (δ / 2)) = 0 := fun x hx ↦
    measure_mono_null (fun y hy ↦ Metric.mem_ball.mpr (by
      have h1 : dist y x < δ / 2 := Metric.mem_ball.mp hy
      have h2 : dist x x₀ < δ / 2 := Metric.mem_ball.mp hx
      linarith [dist_triangle y x x₀])) hx₀
  let Bconst : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 6) * (2 : ℝ) ^ (n + 2) * δ⁻¹
  have hbound : Integrable (fun y ↦ Bconst *
      (Metric.ball x₀ δ)ᶜ.indicator (fun y ↦ ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) y) μ :=
    (integrable_rpow_neg_succ_indicator hμ hδ).const_mul Bconst
  refine continuousAt_of_dominated
    (F := fun x y ↦ rieszKernelDeriv2 n (x - y) k m j) ?_ ?_ hbound ?_
  · filter_upwards [hs_nhds] with x hx
    exact (integrable_rieszKernelDeriv2_of_measure_ball_zero hμ (half_pos hδ)
      (hs_zero x hx) k m j).aestronglyMeasurable
  · filter_upwards [hs_nhds] with x hx
    filter_upwards
      [mem_ae_iff.mpr (by rwa [compl_compl] : μ (Metric.ball x₀ δ)ᶜᶜ = 0)] with y hy
    have hge : δ ≤ ‖x₀ - y‖ := by
      rwa [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
    have hny_pos : 0 < ‖x₀ - y‖ := lt_of_lt_of_le hδ hge
    have hxlt : ‖x - x₀‖ < δ / 2 := by simpa [s, dist_eq_norm] using Metric.mem_ball.mp hx
    have hsep : (1 / 2 : ℝ) * ‖x₀ - y‖ ≤ ‖x - y‖ := by
      have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
      rw [norm_sub_rev x₀ x] at htri; linarith
    have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hsep
    have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp hxy_pos
    rw [Real.norm_eq_abs, Set.indicator_of_mem hy]
    refine (abs_rieszKernelDeriv2_le hxy_ne k m j).trans ?_
    have hpow : ‖x - y‖ ^ (-(n : ℝ) - 2) ≤ (2 : ℝ) ^ (n + 2) * ‖x₀ - y‖ ^ (-(n : ℝ) - 2) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsep
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hny_pos.le,
        show (1 / 2 : ℝ) ^ (-(n : ℝ) - 2) = (2 : ℝ) ^ (n + 2) by
          rw [show -(n : ℝ) - 2 = -((n + 2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]]
    have hinv : ‖x₀ - y‖ ^ (-(n : ℝ) - 2) ≤ δ⁻¹ * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by
      rw [show ‖x₀ - y‖ ^ (-(n : ℝ) - 2) = ‖x₀ - y‖⁻¹ * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) by
        rw [← Real.rpow_neg_one ‖x₀ - y‖, ← Real.rpow_add hny_pos]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hge) (Real.rpow_nonneg hny_pos.le _)
    dsimp only [Bconst]
    calc ((n : ℝ) + 1) * ((n : ℝ) + 6) * ‖x - y‖ ^ (-(n : ℝ) - 2)
        ≤ ((n : ℝ) + 1) * ((n : ℝ) + 6) * ((2 : ℝ) ^ (n + 2) * ‖x₀ - y‖ ^ (-(n : ℝ) - 2)) := by
          gcongr
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 6) *
            ((2 : ℝ) ^ (n + 2) * (δ⁻¹ * ‖x₀ - y‖ ^ (-(n : ℝ) - 1))) := by gcongr
      _ = ((n : ℝ) + 1) * ((n : ℝ) + 6) * (2 : ℝ) ^ (n + 2) * δ⁻¹ *
            ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by ring
  · filter_upwards
      [mem_ae_iff.mpr (by rwa [compl_compl] : μ (Metric.ball x₀ δ)ᶜᶜ = 0)] with y hy
    have hne : x₀ - y ≠ 0 := by
      intro h0
      have : y = x₀ := (sub_eq_zero.mp h0).symm
      subst this; exact hy (Metric.mem_ball_self hδ)
    have hc : ContinuousAt (fun z ↦ rieszKernelDeriv2 n z k m j) (x₀ - y) :=
      (continuousOn_rieszKernelDeriv2 k m j).continuousAt
        (isOpen_compl_singleton.mem_nhds hne)
    exact ContinuousAt.comp (g := fun z ↦ rieszKernelDeriv2 n z k m j)
      (f := fun x ↦ x - y) hc ((continuous_id.sub continuous_const).continuousAt)

/-- Fréchet derivative of $w \mapsto (H_\mu(w)(e_m))_j$ away from $\mathrm{spt} \mu$. -/
lemma hasFDerivAt_rieszFieldGrad_coord {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : HasUpperGrowth n C μ) {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hx₀ : μ (Metric.ball x₀ δ) = 0) (m j : Fin (n + 1)) :
    HasFDerivAt (fun w ↦ (rieszFieldGrad n μ w (EuclideanSpace.single m 1)) j)
      (∑ k : Fin (n + 1), rieszFieldHess n μ k m j x₀ •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) x₀ := by
  let s : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x₀ (δ / 2)
  have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hδ)
  have hs_zero : ∀ x ∈ s, μ (Metric.ball x (δ / 2)) = 0 := fun x hx ↦
    measure_mono_null (fun y hy ↦ Metric.mem_ball.mpr (by
      have h1 : dist y x < δ / 2 := Metric.mem_ball.mp hy
      have h2 : dist x x₀ < δ / 2 := Metric.mem_ball.mp hx
      linarith [dist_triangle y x x₀])) hx₀
  let evalLM : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single m 1))
  have hfun_eq : ∀ᶠ x in 𝓝 x₀,
      (rieszFieldGrad n μ x (EuclideanSpace.single m 1)) j =
      ∫ y, (rieszKernelDeriv n (x - y) (EuclideanSpace.single m 1)) j ∂μ := by
    filter_upwards [hs_nhds] with x hx
    have hint := integrable_rieszKernelDeriv_of_measure_ball_zero hμ (half_pos hδ) (hs_zero x hx)
    simpa [rieszFieldGrad_def, evalLM] using (evalLM.integral_comp_comm hint).symm
  let Bconst : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 6) * (2 : ℝ) ^ (n + 2) * δ⁻¹
  have hbound : Integrable (fun y ↦ Bconst *
      (Metric.ball x₀ δ)ᶜ.indicator (fun y ↦ ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) y) μ :=
    (integrable_rpow_neg_succ_indicator hμ hδ).const_mul Bconst
  have hderiv_int :
      HasFDerivAt (fun x ↦ ∫ y, (rieszKernelDeriv n (x - y) (EuclideanSpace.single m 1)) j ∂μ)
        (∫ y, ∑ k : Fin (n + 1), rieszKernelDeriv2 n (x₀ - y) k m j •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) ∂μ) x₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y ↦ (rieszKernelDeriv n (x - y) (EuclideanSpace.single m 1)) j)
      (F' := fun x y ↦ ∑ k : Fin (n + 1), rieszKernelDeriv2 n (x - y) k m j •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ))
      hs_nhds ?_ ?_ ?_ ?_ hbound ?_
    · filter_upwards [hs_nhds] with x hx
      have hint := integrable_rieszKernelDeriv_of_measure_ball_zero hμ (half_pos hδ) (hs_zero x hx)
      exact (evalLM.integrable_comp hint).aestronglyMeasurable
    · exact evalLM.integrable_comp
        (integrable_rieszKernelDeriv_of_measure_ball_zero hμ hδ hx₀)
    · refine (integrable_finsetSum _ fun k _ ↦ ?_).aestronglyMeasurable
      exact (integrable_rieszKernelDeriv2_of_measure_ball_zero hμ hδ hx₀ k m j).smul_const _
    · filter_upwards
        [mem_ae_iff.mpr (by rwa [compl_compl] : μ (Metric.ball x₀ δ)ᶜᶜ = 0)] with y hy x hx
      have hge : δ ≤ ‖x₀ - y‖ := by
        rwa [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
      have hny_pos : 0 < ‖x₀ - y‖ := lt_of_lt_of_le hδ hge
      have hxlt : ‖x - x₀‖ < δ / 2 := by simpa [s, dist_eq_norm] using Metric.mem_ball.mp hx
      have hsep : (1 / 2 : ℝ) * ‖x₀ - y‖ ≤ ‖x - y‖ := by
        have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
        rw [norm_sub_rev x₀ x] at htri; linarith
      have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hsep
      have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp hxy_pos
      rw [Set.indicator_of_mem hy]
      have hsum_norm : ‖∑ k : Fin (n + 1), rieszKernelDeriv2 n (x - y) k m j •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)‖ ≤
          ((n : ℝ) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 6) * ‖x - y‖ ^ (-(n : ℝ) - 2)) := by
        calc ‖∑ k : Fin (n + 1), rieszKernelDeriv2 n (x - y) k m j •
                (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)‖
            ≤ ∑ k : Fin (n + 1), ‖rieszKernelDeriv2 n (x - y) k m j •
                (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k : Fin (n + 1),
                (((n : ℝ) + 1) * ((n : ℝ) + 6) * ‖x - y‖ ^ (-(n : ℝ) - 2)) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              have hp : ‖(EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                  simpa [Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le v k
              exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans
                (by simpa [mul_one] using abs_rieszKernelDeriv2_le hxy_ne k m j)
          _ = ((n : ℝ) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 6) * ‖x - y‖ ^ (-(n : ℝ) - 2)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
      have hpow : ‖x - y‖ ^ (-(n : ℝ) - 2) ≤ (2 : ℝ) ^ (n + 2) * ‖x₀ - y‖ ^ (-(n : ℝ) - 2) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsep
          (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq ?_
        rw [Real.mul_rpow (by positivity) hny_pos.le,
          show (1 / 2 : ℝ) ^ (-(n : ℝ) - 2) = (2 : ℝ) ^ (n + 2) by
            rw [show -(n : ℝ) - 2 = -((n + 2 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]]
      have hinv : ‖x₀ - y‖ ^ (-(n : ℝ) - 2) ≤ δ⁻¹ * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by
        rw [show ‖x₀ - y‖ ^ (-(n : ℝ) - 2) = ‖x₀ - y‖⁻¹ * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) by
          rw [← Real.rpow_neg_one ‖x₀ - y‖, ← Real.rpow_add hny_pos]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hge) (Real.rpow_nonneg hny_pos.le _)
      refine hsum_norm.trans ?_
      dsimp only [Bconst]
      calc ((n : ℝ) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 6) * ‖x - y‖ ^ (-(n : ℝ) - 2))
          ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 6) *
              ((2 : ℝ) ^ (n + 2) * ‖x₀ - y‖ ^ (-(n : ℝ) - 2))) := by gcongr
        _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 6) *
              ((2 : ℝ) ^ (n + 2) * (δ⁻¹ * ‖x₀ - y‖ ^ (-(n : ℝ) - 1)))) := by gcongr
        _ = ((n : ℝ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 6) * (2 : ℝ) ^ (n + 2) * δ⁻¹ *
              ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by ring
    · filter_upwards
        [mem_ae_iff.mpr (by rwa [compl_compl] : μ (Metric.ball x₀ δ)ᶜᶜ = 0)] with y hy x hx
      have hge : δ ≤ ‖x₀ - y‖ := by
        rwa [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
      have hxlt : ‖x - x₀‖ < δ / 2 := by simpa [s, dist_eq_norm] using Metric.mem_ball.mp hx
      have hxy_ne : x - y ≠ 0 := by
        have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
        rw [norm_sub_rev x₀ x] at htri
        exact norm_pos_iff.mp (by linarith)
      have hcomp := (hasFDerivAt_rieszKernelDeriv_coord hxy_ne m j).comp x
        ((hasFDerivAt_id x).sub_const y)
      rwa [ContinuousLinearMap.comp_id] at hcomp
  have hint_eq : (∫ y, ∑ k : Fin (n + 1), rieszKernelDeriv2 n (x₀ - y) k m j •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) ∂μ) =
      ∑ k : Fin (n + 1), rieszFieldHess n μ k m j x₀ •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) := by
    rw [integral_finsetSum _ fun k _ ↦
      (integrable_rieszKernelDeriv2_of_measure_ball_zero hμ hδ hx₀ k m j).smul_const _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_const, rieszFieldHess_def]
  rw [hint_eq] at hderiv_int
  exact hderiv_int.congr_of_eventuallyEq hfun_eq

/-- Every coordinate function $w \mapsto (\Delta V_\mu(w, z_0))_j$ is $C^2$ harmonic on any open
set $U$ disjoint from $\mathrm{spt} \mu$. -/
theorem isHarmonicOn_rieszDiff_coord {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : HasUpperGrowth n C μ) {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hU_null : ∀ w ∈ U, ∃ δ : ℝ, 0 < δ ∧ μ (Metric.ball w δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0) (j : Fin (n + 1)) :
    IsHarmonicOn n U
      (fun w ↦ (rieszDiff n μ w z₀) j)
      (fun m w ↦ (rieszFieldGrad n μ w (EuclideanSpace.single m 1)) j)
      (fun k m w ↦ rieszFieldHess n μ k m j w) where
  isOpen_U := hU
  u_cont := fun w hw ↦ by
    obtain ⟨δ, hδ, hzero⟩ := hU_null w hw
    have hδm : 0 < min δ δ₀ := lt_min hδ hδ₀
    have hfd := hasFDerivAt_rieszDiff hμ hδm
      (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) hzero)
      (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₀)
    exact ((EuclideanSpace.proj j).continuous.continuousAt.comp
      hfd.continuousAt).continuousWithinAt
  Du_cont := fun m w hw ↦ by
    obtain ⟨δ, hδ, hzero⟩ := hU_null w hw
    have hgc := continuousAt_rieszFieldGrad hμ hδ hzero
    let evalLM : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ :=
      (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single m 1))
    exact (evalLM.continuous.continuousAt.comp hgc).continuousWithinAt
  D2u_cont := fun k m w hw ↦ by
    obtain ⟨δ, hδ, hzero⟩ := hU_null w hw
    exact (continuousAt_rieszFieldHess hμ hδ hzero k m j).continuousWithinAt
  u_deriv := fun w hw ↦ by
    obtain ⟨δ, hδ, hzero⟩ := hU_null w hw
    have hδm : 0 < min δ δ₀ := lt_min hδ hδ₀
    have hfd := hasFDerivAt_rieszDiff hμ hδm
      (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) hzero)
      (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₀)
    have hcomp := (EuclideanSpace.proj j).hasFDerivAt.comp w hfd
    refine hcomp.congr_fderiv ?_
    ext v
    have hclm : (∑ m : Fin (n + 1),
        (rieszFieldGrad n μ w (EuclideanSpace.single m 1)) j •
          (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) v =
        ∑ m : Fin (n + 1), (rieszFieldGrad n μ w (EuclideanSpace.single m 1)) j * v m := by
      change (ContinuousLinearMap.apply ℝ ℝ v) (∑ m : Fin (n + 1),
        (rieszFieldGrad n μ w (EuclideanSpace.single m 1)) j •
          (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) = _
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by
        rw [map_smul, ContinuousLinearMap.apply_apply, smul_eq_mul]; rfl
    rw [ContinuousLinearMap.comp_apply, PiLp.proj_apply, hclm]
    have hv_eq : v = ∑ m : Fin (n + 1), v m • EuclideanSpace.single m (1 : ℝ) := by
      ext i
      change (EuclideanSpace.proj i) v =
        (EuclideanSpace.proj i) (∑ m : Fin (n + 1), v m • EuclideanSpace.single m (1 : ℝ))
      rw [_root_.map_sum, Finset.sum_eq_single i]
      · simp
      · intro m _ hmi; simp [hmi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    conv_lhs => rw [hv_eq]
    rw [_root_.map_sum]
    change (EuclideanSpace.proj j)
        (∑ m : Fin (n + 1), rieszFieldGrad n μ w (v m • EuclideanSpace.single m (1 : ℝ))) = _
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by
      rw [PiLp.proj_apply, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  Du_deriv := fun m w hw ↦ by
    obtain ⟨δ, hδ, hzero⟩ := hU_null w hw
    exact hasFDerivAt_rieszFieldGrad_coord hμ hδ hzero m j
  D2u_symm := fun k m w _ ↦ by
    simp only [rieszFieldHess_def]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ rieszKernelDeriv2_symm (w - y) k m j)
  harmonic := fun w hw ↦ by
    obtain ⟨δ, hδ, hzero⟩ := hU_null w hw
    simp only [rieszFieldHess_def]
    rw [← integral_finsetSum _ fun m _ ↦
      integrable_rieszKernelDeriv2_of_measure_ball_zero hμ hδ hzero m m j]
    have hae : ∀ᵐ y ∂μ, ∑ m : Fin (n + 1), rieszKernelDeriv2 n (w - y) m m j = 0 := by
      filter_upwards
        [mem_ae_iff.mpr (by rwa [compl_compl] : μ (Metric.ball w δ)ᶜᶜ = 0)] with y hy
      have hne : w - y ≠ 0 := by
        intro h0
        have : y = w := (sub_eq_zero.mp h0).symm
        subst this; exact hy (Metric.mem_ball_self hδ)
      exact sum_rieszKernelDeriv2_diag hne j
    rw [integral_congr_ae hae, integral_zero]

/-- Hilbert–Schmidt gradient energy bound: summing squared coordinate partials of all `(n + 1)`
components of `rieszFieldGrad` is bounded by `(n + 1) * ‖rieszFieldGrad n μ w‖ ^ 2`. -/
lemma sum_rieszFieldGrad_coord_sq_le (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ j : Fin (n + 1), ∑ m : Fin (n + 1),
        ((rieszFieldGrad n μ w (EuclideanSpace.single m 1)) j) ^ 2 ≤
      ((n : ℝ) + 1) * ‖rieszFieldGrad n μ w‖ ^ 2 := by
  rw [Finset.sum_comm]
  have hcol : ∀ m : Fin (n + 1),
      ∑ j : Fin (n + 1), ((rieszFieldGrad n μ w (EuclideanSpace.single m 1)) j) ^ 2 ≤
        ‖rieszFieldGrad n μ w‖ ^ 2 := fun m ↦ by
    have hnorm_sq : ∑ j : Fin (n + 1),
        ((rieszFieldGrad n μ w (EuclideanSpace.single m 1)) j) ^ 2 =
        ‖rieszFieldGrad n μ w (EuclideanSpace.single m 1)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq]
    have hle : ‖rieszFieldGrad n μ w (EuclideanSpace.single m 1)‖ ≤
        ‖rieszFieldGrad n μ w‖ := by
      simpa [EuclideanSpace.single, PiLp.norm_single] using
        (rieszFieldGrad n μ w).le_opNorm (EuclideanSpace.single m (1 : ℝ))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc ∑ m : Fin (n + 1), ∑ j : Fin (n + 1),
          ((rieszFieldGrad n μ w (EuclideanSpace.single m 1)) j) ^ 2
      ≤ ∑ _m : Fin (n + 1), ‖rieszFieldGrad n μ w‖ ^ 2 := Finset.sum_le_sum fun m _ ↦ hcol m
    _ = ((n : ℝ) + 1) * ‖rieszFieldGrad n μ w‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring

end RieszFieldHarmonic

section OrthogonalCovariance

variable {n : ℕ}

lemma rieszLayerKernel_map_linearIsometryEquiv
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszLayerKernel n (Q z) = Q (rieszLayerKernel n z) := by
  simp [rieszLayerKernel_def, map_smul]

lemma rieszKernelDeriv_map_linearIsometryEquiv
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z v : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszKernelDeriv n (Q z) (Q v) = Q (rieszKernelDeriv n z v) := by
  simp [rieszKernelDeriv_apply, LinearIsometryEquiv.inner_map_map, map_sub, map_smul]

lemma hasUpperGrowth_map_linearIsometryEquiv {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n C μ)
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    HasUpperGrowth n C (μ.map Q) := by
  refine ⟨hμ.1, fun x r hr ↦ ?_⟩
  rw [Measure.map_apply Q.continuous.measurable measurableSet_ball]
  have hpre : Q ⁻¹' Metric.ball x r = Metric.ball (Q.symm x) r := by
    ext y
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm]
    rw [← Q.norm_map (y - Q.symm x), map_sub, Q.apply_symm_apply]
  rw [hpre]
  exact hμ.2 (Q.symm x) r hr

lemma rieszDiff_map_linearIsometryEquiv
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hint : Integrable (fun y ↦ rieszLayerKernel n (z₁ - y) - rieszLayerKernel n (z₂ - y)) μ) :
    rieszDiff n (μ.map Q) (Q z₁) (Q z₂) = Q (rieszDiff n μ z₁ z₂) := by
  rw [rieszDiff_def, rieszDiff_def]
  have hme : MeasurableEmbedding Q := Q.toHomeomorph.measurableEmbedding
  have hcomp : ∫ y, (rieszLayerKernel n (Q z₁ - y) - rieszLayerKernel n (Q z₂ - y)) ∂(μ.map Q) =
      ∫ y, (rieszLayerKernel n (Q z₁ - Q y) - rieszLayerKernel n (Q z₂ - Q y)) ∂μ :=
    hme.integral_map (fun y ↦ rieszLayerKernel n (Q z₁ - y) - rieszLayerKernel n (Q z₂ - y))
  rw [hcomp]
  have hpt : (fun y ↦ rieszLayerKernel n (Q z₁ - Q y) - rieszLayerKernel n (Q z₂ - Q y)) =
      fun y ↦ Q (rieszLayerKernel n (z₁ - y) - rieszLayerKernel n (z₂ - y)) := by
    ext y
    rw [← map_sub Q z₁ y, ← map_sub Q z₂ y, rieszLayerKernel_map_linearIsometryEquiv,
      rieszLayerKernel_map_linearIsometryEquiv, ← map_sub]
  rw [hpt]
  exact Q.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint

lemma rieszFieldGrad_map_linearIsometryEquiv
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hint : Integrable (fun y ↦ rieszKernelDeriv n (x - y)) μ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszFieldGrad n (μ.map Q) (Q x) (Q v) = Q (rieszFieldGrad n μ x v) := by
  have hme : MeasurableEmbedding Q := Q.toHomeomorph.measurableEmbedding
  have hint_map : Integrable (fun y ↦ rieszKernelDeriv n (Q x - y)) (μ.map Q) := by
    rw [hme.integrable_map_iff]
    have hfun : (fun y ↦ rieszKernelDeriv n (Q x - Q y)) =
        fun y ↦ Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((rieszKernelDeriv n (x - y)).comp
            Q.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
      ext y w
      simp only [ContinuousLinearMap.comp_apply]
      change (rieszKernelDeriv n (Q x - Q y) w) _ =
        (Q (rieszKernelDeriv n (x - y) (Q.symm w))) _
      rw [← map_sub Q x y, ← rieszKernelDeriv_map_linearIsometryEquiv Q (x - y) (Q.symm w),
        Q.apply_symm_apply]
    rw [show (fun y ↦ rieszKernelDeriv n (Q x - y)) ∘ Q =
      fun y ↦ rieszKernelDeriv n (Q x - Q y) from rfl, hfun]
    let Lcomp : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
      ((ContinuousLinearMap.compL ℝ _ _ _) Q.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((ContinuousLinearMap.compL ℝ _ _ _).flip
          Q.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    exact Lcomp.integrable_comp hint
  rw [rieszFieldGrad_def, rieszFieldGrad_def]
  have heval1 :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Q v)).integral_comp_comm
      hint_map
  have heval2 :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) v).integral_comp_comm hint
  change (ContinuousLinearMap.apply ℝ _ (Q v)) (∫ y, rieszKernelDeriv n (Q x - y) ∂(μ.map Q)) =
    Q ((ContinuousLinearMap.apply ℝ _ v) (∫ y, rieszKernelDeriv n (x - y) ∂μ))
  rw [← heval1, ← heval2, hme.integral_map]
  simp only [ContinuousLinearMap.apply_apply]
  have hpt : (fun y ↦ rieszKernelDeriv n (Q x - Q y) (Q v)) =
      fun y ↦ Q (rieszKernelDeriv n (x - y) v) := by
    ext y
    rw [← map_sub Q x y, rieszKernelDeriv_map_linearIsometryEquiv]
  rw [hpt]
  exact Q.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    ((ContinuousLinearMap.apply ℝ _ v).integrable_comp hint)

lemma norm_rieszFieldGrad_map_linearIsometryEquiv
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hint : Integrable (fun y ↦ rieszKernelDeriv n (x - y)) μ) :
    ‖rieszFieldGrad n (μ.map Q) (Q x)‖ = ‖rieszFieldGrad n μ x‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    have h1 := rieszFieldGrad_map_linearIsometryEquiv Q hint (Q.symm w)
    rw [Q.apply_symm_apply] at h1
    rw [h1, Q.norm_map]
    simpa [Q.symm.norm_map] using (rieszFieldGrad n μ x).le_opNorm (Q.symm w)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h1 := rieszFieldGrad_map_linearIsometryEquiv Q hint v
    rw [← Q.norm_map (rieszFieldGrad n μ x v), ← h1]
    simpa [Q.norm_map] using (rieszFieldGrad n (μ.map Q) (Q x)).le_opNorm (Q v)

end OrthogonalCovariance

end MeasureTheory
